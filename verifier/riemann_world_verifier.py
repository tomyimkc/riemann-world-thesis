#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Riemann-World(TM) independent verifier for the published equations.

Read-only, pure Python standard library, deterministic (fixed seeds, no clock,
no randomness beyond an explicit SplitMix64 PRNG).

This file re-implements the published equations from scratch. It is NOT a port
of any production engine and does NOT reproduce private benchmark receipts.

License: Evaluation & Non-Commercial Academic Attribution License only.
Non-commercial academic use only. Cite Kin Cheong Yim, Riemann-World(TM),
DOI placeholder 10.5281/zenodo.XXXXXXX, ORCID 0009-0005-9520-0033.
"""

import argparse
import hashlib
import math
import struct
import sys

MASK64 = (1 << 64) - 1
R0 = 25.0
R_EARTH = 6.378e6  # nominal Earth radius used for BF16 ECEF-scale check (m)

# Fixed seeds (hex constants; never derived from clocks)
SEED_RADIAL = 0x5241570000000001
SEED_MIXED = 0x4D49585000000002
SEED_MIXED_SANITY = 0x4631360000000002
SEED_SPD = 0x5350440000000003
SEED_CAYLEY = 0x4341594C00000004
SEED_PROJ = 0x50524F4A00000005


# ---------------------------------------------------------------------------
# Deterministic PRNG (SplitMix64) and small vector/matrix helpers
# ---------------------------------------------------------------------------

class SplitMix64:
    """Explicit deterministic PRNG; no dependence on time or OS randomness."""

    def __init__(self, seed):
        self.state = seed & MASK64
        self._spare = None

    def next_u64(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def uniform(self):
        """Uniform float in [0, 1)."""
        return (self.next_u64() >> 11) * (2.0 ** -53)

    def gauss(self):
        """Standard normal via Box-Muller (deterministic, cached pair)."""
        if self._spare is not None:
            v = self._spare
            self._spare = None
            return v
        while True:
            u1 = self.uniform()
            u2 = self.uniform()
            if u1 > 0.0:
                break
        r = math.sqrt(-2.0 * math.log(u1))
        th = 2.0 * math.pi * u2
        self._spare = r * math.sin(th)
        return r * math.cos(th)


def v_add(a, b):
    return [a[i] + b[i] for i in range(len(a))]


def v_sub(a, b):
    return [a[i] - b[i] for i in range(len(a))]


def v_scale(a, s):
    return [a[i] * s for i in range(len(a))]


def v_dot(a, b):
    return sum(a[i] * b[i] for i in range(len(a)))


def v_norm(a):
    return math.sqrt(v_dot(a, a))


def unit_dir(rng, dim=3):
    while True:
        v = [rng.gauss() for _ in range(dim)]
        n = v_norm(v)
        if n > 0.0:
            return [c / n for c in v]


def random_ball(rng, radius, count, dim=3):
    pts = []
    for _ in range(count):
        d = unit_dir(rng, dim)
        r = radius * (rng.uniform() ** (1.0 / dim))
        pts.append(v_scale(d, r))
    return pts


def random_shell(rng, radius, count, dim=3):
    return [v_scale(unit_dir(rng, dim), radius) for _ in range(count)]


def identity(n):
    return [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]


def transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
            for i in range(n)]


def mat_vec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def mat_fmt(M):
    return "[" + ", ".join("[" + ", ".join("{:.6g}".format(v) for v in row) + "]"
                           for row in M) + "]"


class CholeskyError(Exception):
    pass


def cholesky(A):
    """Pure-Python lower Cholesky; raises CholeskyError on a non-positive pivot."""
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                if not (s > 0.0):
                    raise CholeskyError("non-positive pivot {:.6e} at index {}".format(s, i))
                L[i][j] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return L


def jacobi_eigen(A, tol=1e-15, max_sweeps=100):
    """Symmetric eigen-decomposition (Jacobi rotations). Returns (values, V)."""
    n = len(A)
    a = [row[:] for row in A]
    v = identity(n)
    for _ in range(max_sweeps):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > mx:
                    mx = abs(a[i][j])
                    p, q = i, j
        if mx <= tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for i in range(n):
            aip, aiq = a[i][p], a[i][q]
            a[i][p] = c * aip - s * aiq
            a[i][q] = s * aip + c * aiq
        for j in range(n):
            apj, aqj = a[p][j], a[q][j]
            a[p][j] = c * apj - s * aqj
            a[q][j] = s * apj + c * aqj
        for i in range(n):
            vip, viq = v[i][p], v[i][q]
            v[i][p] = c * vip - s * viq
            v[i][q] = s * vip + c * viq
    return [a[i][i] for i in range(n)], v


def spd_power(A, t):
    """Matrix power of an SPD matrix via symmetric eigen-decomposition."""
    w, V = jacobi_eigen(A)
    n = len(A)
    D = [[0.0] * n for _ in range(n)]
    for i in range(n):
        if not (w[i] > 0.0):
            raise CholeskyError("spd_power: non-positive eigenvalue {:.6e}".format(w[i]))
        D[i][i] = w[i] ** t
    return mat_mul(mat_mul(V, D), transpose(V))


def solve_linear(A, b):
    """Gaussian elimination with partial pivoting."""
    n = len(A)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-300:
            raise ValueError("singular matrix in solve_linear")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            f = M[r][col] / pv
            if f != 0.0:
                for c in range(col, n + 1):
                    M[r][c] -= f * M[col][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return x


# ---------------------------------------------------------------------------
# Pillar 1: C^1 radial contraction phi_{r0}: R^3 -> B_2(0)
# ---------------------------------------------------------------------------

def radial_profile(r, r0):
    if r <= r0:
        return r / r0
    return 2.0 - r0 / r


def contract(x, r0):
    r = v_norm(x)
    if r == 0.0:
        return [0.0, 0.0, 0.0]
    if r <= r0:
        f = 1.0 / r0
    else:
        f = (2.0 - r0 / r) / r
    return [x[0] * f, x[1] * f, x[2] * f]


def inverse_contract(u, r0):
    rho = v_norm(u)
    if rho == 0.0:
        return [0.0, 0.0, 0.0]
    if rho <= 1.0:
        scale = r0
    else:
        if rho >= 2.0:
            raise ValueError("inverse_contract: ||u|| >= 2 outside B_2(0)")
        scale = r0 / (rho * (2.0 - rho))
    return [u[0] * scale, u[1] * scale, u[2] * scale]


def check_radial():
    rng = SplitMix64(SEED_RADIAL)
    r0 = R0
    details = []

    # Seam value at ||x|| = r0
    seam_max = 0.0
    for _ in range(16):
        d = unit_dir(rng)
        u = contract(v_scale(d, r0), r0)
        seam_max = max(seam_max, abs(v_norm(u) - 1.0))

    # Strict monotonicity of the radial profile on a dense radius grid
    radii = [r0 * i / 400.0 for i in range(0, 1601)]
    radii += [r0 * (1.0 - 1e-9), r0 * (1.0 + 1e-9)]
    radii.sort()
    mono_ok = True
    min_step = float("inf")
    prev = radial_profile(0.0, r0)
    for r in radii[1:]:
        val = radial_profile(r, r0)
        if not (val > prev):
            mono_ok = False
        min_step = min(min_step, val - prev)
        prev = val

    # Explicit-inverse round trips in both directions
    max_rt_fwd_inv = 0.0
    max_rt_inv_fwd = 0.0
    for _ in range(200):
        r = r0 * (rng.uniform() * 6.0)
        x = v_scale(unit_dir(rng), r)
        x2 = inverse_contract(contract(x, r0), r0)
        max_rt_fwd_inv = max(max_rt_fwd_inv, v_norm(v_sub(x2, x)))

        rho = 0.001 + rng.uniform() * 1.978
        u = v_scale(unit_dir(rng), rho)
        u2 = contract(inverse_contract(u, r0), r0)
        max_rt_inv_fwd = max(max_rt_inv_fwd, v_norm(v_sub(u2, u)))
    for eps in (1e-9, 0.0, -1e-9):
        x = v_scale((0.6, -0.8, 0.0), r0 * (1.0 + eps))
        x2 = inverse_contract(contract(x, r0), r0)
        max_rt_fwd_inv = max(max_rt_fwd_inv, v_norm(v_sub(x2, x)))

    far_norm = v_norm(contract(v_scale(unit_dir(rng), 1000.0 * r0), r0))

    # Numerical C^1 seam agreement: left/right difference quotients -> 1/r0
    target = 1.0 / r0
    h_list = [1e-3, 1e-6]
    left_errs, right_errs = [], []
    for h in h_list:
        left = (radial_profile(r0, r0) - radial_profile(r0 - h, r0)) / h
        right = (radial_profile(r0 + h, r0) - radial_profile(r0, r0)) / h
        left_errs.append(abs(left - target))
        right_errs.append(abs(right - target))
    ratio = right_errs[0] / right_errs[1] if right_errs[1] > 0.0 else float("inf")

    details.append("r0 = {:.1f} m; seam value max ||phi(d*r0)|| - 1 = {:.3e}".format(r0, seam_max))
    details.append("strict monotonicity over {} radii in [0, 4*r0]: {}; smallest radial step = {:.3e}".format(
        len(radii), mono_ok, min_step))
    details.append("round trip forward->inverse max error = {:.3e} m; inverse->forward max error = {:.3e}".format(
        max_rt_fwd_inv, max_rt_inv_fwd))
    details.append("max contracted norm at 1000*r0 = {:.12f} (< 2; approaches the open ball boundary B_2(0))".format(far_norm))
    details.append("C^1 seam: left diff-quotient error {:.3e} (h=1e-3) -> {:.3e} (h=1e-6); right {:.3e} -> {:.3e}; "
                   "both converge to 1/r0 = {:.6f} 1/m; right ratio = {:.1f} (expected ~1000)".format(
                       left_errs[0], left_errs[1], right_errs[0], right_errs[1], target, ratio))

    ok = (seam_max < 1e-12 and mono_ok and min_step > 0.0
          and max_rt_fwd_inv < 1e-9 and max_rt_inv_fwd < 1e-9
          and far_norm < 2.0
          and left_errs[1] < 1e-9 and right_errs[1] < 1e-7 and ratio > 500.0)
    return ok, details


# ---------------------------------------------------------------------------
# Pillar 1: IEEE binary16 round-to-nearest-even and bfloat16 truncation
# ---------------------------------------------------------------------------

def f64_to_bits(x):
    return struct.unpack(">Q", struct.pack(">d", x))[0]


def _round_shift(v, shift):
    """Round non-negative integer v / 2^shift to nearest, ties to even."""
    if shift <= 0:
        return v << (-shift)
    q = v >> shift
    rem = v & ((1 << shift) - 1)
    half = 1 << (shift - 1)
    if rem > half or (rem == half and (q & 1)):
        q += 1
    return q


def float_to_fp16_bits(x):
    """IEEE 754 binary16 encoding from a Python float (round-to-nearest-even)."""
    b = f64_to_bits(x)
    sign = (b >> 63) & 1
    exp = (b >> 52) & 0x7FF
    frac = b & ((1 << 52) - 1)
    if exp == 0x7FF:
        if frac:
            return (sign << 15) | 0x7E00
        return (sign << 15) | 0x7C00
    if exp == 0:
        # Double subnormals are many orders below the FP16 minimum subnormal.
        return sign << 15
    e = exp - 1023
    keep = (1 << 52) | frac
    if e >= -14:
        q = _round_shift(keep, 42)
        if q == 2048:
            q = 1024
            e += 1
        e16 = e + 15
        if e16 >= 31:
            return (sign << 15) | 0x7C00
        return (sign << 15) | (e16 << 10) | (q & 0x3FF)
    if e < -25:
        return sign << 15
    q = _round_shift(keep, 28 - e)
    if q == 0:
        return sign << 15
    if q >= 1024:
        return (sign << 15) | (1 << 10)
    return (sign << 15) | q


def fp16_bits_to_float(bits):
    bits &= 0xFFFF
    sign = -1.0 if (bits & 0x8000) else 1.0
    e16 = (bits >> 10) & 0x1F
    m = bits & 0x3FF
    if e16 == 31:
        return sign * math.inf if m == 0 else math.nan
    if e16 == 0:
        return sign * m * (2.0 ** -24)
    return sign * (1024 + m) * (2.0 ** (e16 - 25))


def float_to_f32_bits(x):
    try:
        return struct.unpack(">I", struct.pack(">f", x))[0]
    except OverflowError:
        return 0xFF800000 if x < 0.0 else 0x7F800000


def bf16_truncate(x):
    """bfloat16 truncation: keep the top 16 bits of the IEEE binary32 value."""
    top = float_to_f32_bits(x) >> 16
    return struct.unpack(">f", struct.pack(">I", top << 16))[0]


def fp16_contract_error_mm(pts, r0):
    sq = 0.0
    mx = 0.0
    for x in pts:
        u = contract(x, r0)
        uq = [fp16_bits_to_float(float_to_fp16_bits(c)) for c in u]
        xh = inverse_contract(uq, r0)
        err = v_norm(v_sub(xh, x)) * 1000.0
        sq += err * err
        mx = max(mx, err)
    return math.sqrt(sq / len(pts)), mx


def bf16_ecef_error_mm(pts):
    """Truncate raw ECEF-scale coordinates to bfloat16 and measure error (mm)."""
    lat0 = math.radians(22.0)
    lon0 = math.radians(114.0)
    sp, cp = math.sin(lat0), math.cos(lat0)
    sl, cl = math.sin(lon0), math.cos(lon0)
    up = [cp * cl, cp * sl, sp]
    east = [-sl, cl, 0.0]
    north = [-sp * cl, -sp * sl, cp]
    origin = v_scale(up, R_EARTH)
    sq = 0.0
    mx = 0.0
    for x in pts:
        p = [origin[i] + east[i] * x[0] + north[i] * x[1] + up[i] * x[2]
             for i in range(3)]
        q = [bf16_truncate(c) for c in p]
        err = v_norm(v_sub(q, p)) * 1000.0
        sq += err * err
        mx = max(mx, err)
    return math.sqrt(sq / len(pts)), mx


def check_mixed_precision():
    rng = SplitMix64(SEED_MIXED)
    sanity = SplitMix64(SEED_MIXED_SANITY)
    details = []

    # Encoder sanity: compare our binary16 implementation with struct's 'e' format
    bit_mismatch = 0
    dec_mismatch = 0
    tested = 0
    vals = [(sanity.uniform() * 2.0 - 1.0) * 4.0 for _ in range(1024)]
    for k in range(-24, 16):
        vals.append((sanity.uniform() * 2.0 - 1.0) * (2.0 ** k))
    vals += [0.0, -0.0, 1.0, -1.0, 65504.0, -65504.0, 2.0 ** -14, 2.0 ** -24,
             2.0 ** -25, 1.0 + 2.0 ** -10, 1.0 + 2.0 ** -11]
    for x in vals:
        try:
            ref_bits = struct.unpack(">H", struct.pack(">e", x))[0]
            ref_val = struct.unpack(">e", struct.pack(">H", ref_bits))[0]
        except (OverflowError, struct.error):
            continue
        got = float_to_fp16_bits(x)
        tested += 1
        if got != ref_bits:
            bit_mismatch += 1
        got_val = fp16_bits_to_float(got)
        if got_val != ref_val and not (got_val == 0.0 and ref_val == 0.0):
            dec_mismatch += 1

    # Points inside and on the r0 = 25 m chart ball
    ball = random_ball(rng, R0, 2048)
    rms_ball, max_ball = fp16_contract_error_mm(ball, R0)
    rms_half, _ = fp16_contract_error_mm(random_shell(rng, 0.5, 1024), R0)
    rms_10, _ = fp16_contract_error_mm(random_shell(rng, 10.0, 1024), R0)
    rms_25, _ = fp16_contract_error_mm(random_shell(rng, 25.0, 1024), R0)

    # Same physical points, raw ECEF-scale coordinates truncated to bfloat16
    rms_bf16, max_bf16 = bf16_ecef_error_mm(ball)
    ratio = rms_bf16 / rms_ball if rms_ball > 0.0 else float("inf")

    # Gate for the 10 m shell is the worst-case 3D FP16 rounding bound there:
    # sqrt(3) * 0.5 * ulp(0.4) * r0 = sqrt(3) * 0.5 * 2^-12 * 25 m = 5.286 mm.
    gate_10 = rms_10 < 5.3
    gate_ball = rms_ball < 12.2  # half of one FP16 ulp at ||u|| = 1 (25 m * 0.5 * 2^-10), in mm
    gate_ratio = rms_bf16 > 1000.0 * rms_ball

    details.append("FP16 RNE encoder sanity vs struct 'e' on {} values: bit mismatches = {}, decode mismatches = {}".format(
        tested, bit_mismatch, dec_mismatch))
    details.append("FP16 contracted chart (r0 = 25 m, 2048 points uniform in ball): RMS = {:.4f} mm (max {:.4f} mm)".format(
        rms_ball, max_ball))
    details.append("FP16 contracted chart shells (1024 points each): 0.5 m RMS = {:.4f} mm; 10 m RMS = {:.4f} mm; 25 m RMS = {:.4f} mm".format(
        rms_half, rms_10, rms_25))
    details.append("BF16 truncation of raw ECEF-scale coordinates (R_earth = 6.378e6 m, synthetic origin, same 2048 points): "
                   "RMS = {:.1f} mm (max {:.1f} mm)".format(rms_bf16, max_bf16))
    details.append("ratio BF16_RMS / FP16_ball_RMS = {:.1f}; gates: FP16@10m < 5.3 mm (worst-case FP16 rounding bound at 10 m = 5.286 mm) = {}, "
                   "FP16 ball < 12.2 mm (half ulp at ||u|| = 1) = {}, ratio > 1000 = {}".format(
                       ratio, gate_10, gate_ball, gate_ratio))
    details.append("note: independent re-implementation of the published equations; these numbers need not reproduce the private benchmark numbers exactly.")

    ok = (bit_mismatch == 0 and dec_mismatch == 0 and gate_10 and gate_ball and gate_ratio)
    return ok, details


# ---------------------------------------------------------------------------
# Pillar 2: SPD / Gram mechanism
# ---------------------------------------------------------------------------

def euclid_blend(A, B, t):
    n = len(A)
    return [[(1.0 - t) * A[i][j] + t * B[i][j] for j in range(n)] for i in range(n)]


def airm_geodesic(A, B, t):
    A_half = spd_power(A, 0.5)
    A_mhalf = spd_power(A, -0.5)
    D = mat_mul(mat_mul(A_mhalf, B), A_mhalf)
    Dt = spd_power(D, t)
    return mat_mul(mat_mul(A_half, Dt), A_half)


def check_spd():
    rng = SplitMix64(SEED_SPD)
    details = []
    n = 3

    # Seeded SPD Sigma = L L^T
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            if i == j:
                L[i][j] = 0.6 + rng.uniform() * 1.4
            else:
                L[i][j] = rng.gauss() * 0.8
    Sigma = mat_mul(L, transpose(L))
    det_sigma = det3(Sigma)

    # Seeded full-rank Jacobian J
    J = [[rng.gauss() for _ in range(n)] for _ in range(n)]
    abs_det_j = abs(det3(J))

    # Gram congruence G = J Sigma J^T
    G = mat_mul(mat_mul(J, Sigma), transpose(J))
    asym = max(abs(G[i][j] - G[j][i]) for i in range(n) for j in range(n))
    eigG, _ = jacobi_eigen(G)
    min_eig_G = min(eigG)
    chol_ok = True
    chol_msg = "PASS"
    try:
        Lg = cholesky(G)
        diag = ", ".join("{:.6e}".format(Lg[i][i]) for i in range(n))
        chol_msg = "PASS (diag L = " + diag + ")"
    except CholeskyError as exc:
        chol_ok = False
        chol_msg = "FAIL: " + str(exc)

    # Failure the design avoids: naive Euclidean blends leaving the SPD cone
    A = [[1.0, 0.0], [0.0, 0.05]]
    B = [[0.05, 0.0], [0.0, 1.0]]

    convex_min_eig = float("inf")
    for k in range(101):
        M = euclid_blend(A, B, k / 100.0)
        eigs, _ = jacobi_eigen(M)
        convex_min_eig = min(convex_min_eig, min(eigs))

    first_fail_t = None
    first_fail_eig = None
    first_fail_msg = ""
    for k in range(100, 201):
        t = k / 100.0
        M = euclid_blend(A, B, t)
        eigs, _ = jacobi_eigen(M)
        me = min(eigs)
        if me <= 0.0:
            first_fail_t = t
            first_fail_eig = me
            try:
                cholesky(M)
                first_fail_msg = "unexpectedly succeeded"
            except CholeskyError as exc:
                first_fail_msg = "Cholesky fails: " + str(exc)
            break

    t_ext = 1.25
    M_ext = euclid_blend(A, B, t_ext)
    eigs_ext, _ = jacobi_eigen(M_ext)
    min_eig_ext = min(eigs_ext)
    try:
        cholesky(M_ext)
        ext_chol = "unexpectedly succeeded"
    except CholeskyError as exc:
        ext_chol = "fails: " + str(exc)

    M_airm = airm_geodesic(A, B, t_ext)
    eigs_airm, _ = jacobi_eigen(M_airm)
    min_eig_airm = min(eigs_airm)
    airm_chol = True
    try:
        cholesky(M_airm)
    except CholeskyError:
        airm_chol = False

    details.append("Sigma = L L^T (seeded 3x3, det = {:.6e}); J full-rank (|det J| = {:.6e})".format(
        det_sigma, abs_det_j))
    details.append("G = J Sigma J^T: asymmetry = {:.3e}; min eigenvalue = {:.6e} (> 0); Cholesky {}".format(
        asym, min_eig_G, chol_msg))
    details.append("Euclidean convex blend A=diag(1.0, 0.05), B=diag(0.05, 1.0) over t in [0,1] (101 samples): "
                   "min eigenvalue = {:.6e} (> 0; SPD cone is convex)".format(convex_min_eig))
    details.append("naive Euclidean extrapolation: first Cholesky failure on grid at t = {} (min eigenvalue = {:.6e}; {}); "
                   "at t = 1.25 min eigenvalue = {:.6e}, Cholesky {}".format(
                       "none" if first_fail_t is None else "{:.2f}".format(first_fail_t),
                       float("nan") if first_fail_eig is None else first_fail_eig,
                       first_fail_msg, min_eig_ext, ext_chol))
    details.append("AIRM geodesic at t = 1.25: min eigenvalue = {:.6e} (> 0), Cholesky {} (stays SPD)".format(
        min_eig_airm, "PASS" if airm_chol else "FAIL"))
    details.append("note: for t in [0,1] a Euclidean convex blend of two SPD matrices is always SPD; loss of positive-definiteness "
                   "appears when a naive Euclidean blend/extrapolation leaves the convex hull (e.g. temporal overshoot), which the "
                   "AIRM / Log-Cholesky design avoids. Convexity is stated explicitly so the claim is not overstated.")

    ok = (asym < 1e-12 and min_eig_G > 0.0 and chol_ok
          and convex_min_eig > 0.0
          and first_fail_t is not None and first_fail_eig is not None and first_fail_eig <= 0.0
          and min_eig_ext <= 0.0 and not ext_chol.startswith("unexpectedly")
          and min_eig_airm > 0.0 and airm_chol)
    return ok, details


# ---------------------------------------------------------------------------
# Pillar 3: Cayley unitary step and Minkowski hyperboloid invariant
# ---------------------------------------------------------------------------

def check_cayley():
    rng = SplitMix64(SEED_CAYLEY)
    details = []
    n = 8

    B = [[rng.gauss() for _ in range(n)] for _ in range(n)]
    A = [[B[i][j] - B[j][i] for j in range(n)] for i in range(n)]
    skew_err = max(abs(A[i][j] + A[j][i]) for i in range(n) for j in range(n))

    dt = 0.05
    M1 = [[(1.0 if i == j else 0.0) - 0.5 * dt * A[i][j] for j in range(n)] for i in range(n)]
    M2 = [[(1.0 if i == j else 0.0) + 0.5 * dt * A[i][j] for j in range(n)] for i in range(n)]

    # Build U = M1^{-1} M2 column by column, verify orthogonality
    U_cols = []
    for j in range(n):
        e = [1.0 if i == j else 0.0 for i in range(n)]
        U_cols.append(solve_linear(M1, mat_vec(M2, e)))
    U = [[U_cols[j][i] for j in range(n)] for i in range(n)]
    UtU = mat_mul(transpose(U), U)
    orth_err = max(abs(UtU[i][j] - (1.0 if i == j else 0.0)) for i in range(n) for j in range(n))

    # 100 Cayley steps applied to a seeded vector in float64
    z = [rng.gauss() for _ in range(n)]
    z0_norm = v_norm(z)
    max_drift = 0.0
    steps = 100
    for _ in range(steps):
        rhs = mat_vec(M2, z)
        y = solve_linear(M1, rhs)
        nz = v_norm(z)
        ny = v_norm(y)
        max_drift = max(max_drift, abs(ny - nz) / nz)
        z = y
    final_drift = abs(v_norm(z) - z0_norm) / z0_norm

    # Minkowski hyperboloid invariant on L_K^32
    K = 1.0
    xs = [rng.gauss() for _ in range(32)]
    s2 = sum(v * v for v in xs)
    x0 = math.sqrt(s2 + K)
    inv_err = abs(-x0 * x0 + s2 + K) / K

    eta = 0.7
    ch, sh = math.cosh(eta), math.sinh(eta)
    x0b = ch * x0 + sh * xs[0]
    xsb = xs[:]
    xsb[0] = sh * x0 + ch * xs[0]
    s2b = sum(v * v for v in xsb)
    inv_err_boost = abs(-x0b * x0b + s2b + K) / K

    details.append("A = B - B^T (8x8 seeded): max |A + A^T| = {:.3e}; dt = {:.2f}, {} steps, float64".format(
        skew_err, dt, steps))
    details.append("U = (I - 0.5*dt*A)^-1 (I + 0.5*dt*A): max |U^T U - I| = {:.3e}".format(orth_err))
    details.append("max per-step relative norm drift | ||y|| - ||z|| | / ||z|| = {:.3e}; final drift vs initial = {:.3e}".format(
        max_drift, final_drift))
    details.append("exact norm conservation is an algebraic theorem for skew A (Cayley transform); the measured value above is "
                   "float64 finite-precision drift only (gate < 1e-10)")
    details.append("Minkowski hyperboloid L_K^32: K = {:.1f}, x0 = sqrt(||x_s||^2 + K); | -x0^2 + ||x_s||^2 + K | / K = {:.3e}".format(
        K, inv_err))
    details.append("Lorentz boost eta = {:.1f} along x_s[0] preserves invariant: | -x0'^2 + ||x_s'||^2 + K | / K = {:.3e}".format(
        eta, inv_err_boost))

    ok = (skew_err == 0.0 and orth_err < 1e-12 and max_drift < 1e-10 and final_drift < 1e-10
          and inv_err < 1e-12 and inv_err_boost < 1e-11)
    return ok, details


# ---------------------------------------------------------------------------
# Pillar 5: horizon-ratio depth invariance and collinear off-axis frustum
# ---------------------------------------------------------------------------

def rot_x(a):
    c, s = math.cos(a), math.sin(a)
    return [[1.0, 0.0, 0.0], [0.0, c, -s], [0.0, s, c]]


def rot_y(a):
    c, s = math.cos(a), math.sin(a)
    return [[c, 0.0, s], [0.0, 1.0, 0.0], [-s, 0.0, c]]


def rot_z(a):
    c, s = math.cos(a), math.sin(a)
    return [[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]]


def check_projective():
    details = []
    fx = fy = 1200.0
    cx, cy = 960.0, 540.0
    K_master = [[fx, 0.0, cx], [0.0, fy, cy], [0.0, 0.0, 1.0]]
    horizon_row = cy  # zero pitch / roll: horizon is the principal row
    h_cam = 1.6
    depths = [1.5, 2.0, 5.0, 10.0, 25.0, 50.0, 500.0, 5000.0]
    laterals = [-3.0, -0.5, 0.0, 2.0, 4.0]
    scale = fy * h_cam

    # Horizon-ratio law on the master image
    max_prod_rel = 0.0
    max_ratio_rel = 0.0
    for X in laterals:
        offs = []
        for Z in depths:
            v = cy + fy * h_cam / Z  # ground point at Y = -h_cam: v = cy - fy*(Y/Z)
            dv = v - horizon_row
            max_prod_rel = max(max_prod_rel, abs(Z * dv - scale) / scale)
            offs.append(dv)
        for i in range(len(depths)):
            for j in range(i + 1, len(depths)):
                lhs = depths[i] / depths[j]  # Z_i / Z_j
                rhs = offs[j] / offs[i]      # dv_j / dv_i
                max_ratio_rel = max(max_ratio_rel, abs(lhs - rhs) / lhs)

    # Vertical crop/shift (and optional rescale): horizon row moves with the image
    y0_crop, sy_crop = 90.0, 1.25
    crop_prod_rel = 0.0
    crop_ratio_rel = 0.0
    for X in laterals:
        offs = []
        for Z in depths:
            v_master = cy + fy * h_cam / Z
            v_crop = sy_crop * (v_master - y0_crop)
            vh_crop = sy_crop * (horizon_row - y0_crop)
            dv = v_crop - vh_crop
            crop_prod_rel = max(crop_prod_rel, abs(Z * dv - sy_crop * scale) / (sy_crop * scale))
            offs.append(dv)
        for i in range(len(depths)):
            for j in range(i + 1, len(depths)):
                lhs = depths[i] / depths[j]
                rhs = offs[j] / offs[i]
                crop_ratio_rel = max(crop_ratio_rel, abs(lhs - rhs) / lhs)

    # Collinear off-axis frustum equivalence: K_roi * R = S_crop * K_master * R
    x0_crop, y0_crop2 = 160.0, 90.0
    sx_crop, sy_crop2 = 1.5, 1.5
    S_crop = [[sx_crop, 0.0, -sx_crop * x0_crop],
              [0.0, sy_crop2, -sy_crop2 * y0_crop2],
              [0.0, 0.0, 1.0]]
    K_roi = mat_mul(S_crop, K_master)
    # Explicit shifted intrinsics (same value written independently):
    K_roi_explicit = [[sx_crop * fx, 0.0, sx_crop * (cx - x0_crop)],
                      [0.0, sy_crop2 * fy, sy_crop2 * (cy - y0_crop2)],
                      [0.0, 0.0, 1.0]]
    roi_match = max(abs(K_roi[i][j] - K_roi_explicit[i][j]) for i in range(3) for j in range(3))

    R = mat_mul(rot_z(math.radians(20.0)), mat_mul(rot_y(math.radians(5.0)), rot_x(math.radians(2.0))))
    lhs_m = mat_mul(K_roi, R)
    rhs_m = mat_mul(S_crop, mat_mul(K_master, R))
    eq_err = max(abs(lhs_m[i][j] - rhs_m[i][j]) for i in range(3) for j in range(3))

    rng = SplitMix64(SEED_PROJ)
    max_px_err = 0.0
    for _ in range(64):
        p_world = [rng.uniform() * 10.0 - 5.0, rng.uniform() * 10.0 - 5.0,
                   15.0 + rng.uniform() * 10.0]
        p_cam = mat_vec(R, p_world)
        a = mat_vec(K_roi, p_cam)
        b = mat_vec(S_crop, mat_vec(K_master, p_cam))
        pa = (a[0] / a[2], a[1] / a[2])
        pb = (b[0] / b[2], b[1] / b[2])
        max_px_err = max(max_px_err, abs(pa[0] - pb[0]), abs(pa[1] - pb[1]))

    details.append("pinhole K_master = {}; horizon row v_h = {:.1f} (zero pitch/roll); camera height h = {:.1f} m; "
                   "ground point Y = -h gives v = c_y + f_y*h/Z and offset dv = v - v_h = f_y*h/Z".format(
                       mat_fmt(K_master), horizon_row, h_cam))
    details.append("horizon-ratio law Z_i * dv_i = f_y*h: max relative error = {:.3e}; Z_i/Z_j vs dv_j/dv_i "
                   "max relative error = {:.3e} (8 depths x 5 lateral offsets)".format(max_prod_rel, max_ratio_rel))
    details.append("vertical crop/shift (y0 = 90, sy = 1.25): Z_i * dv'_i = sy*f_y*h max relative error = {:.3e}; "
                   "ratio error = {:.3e} (invariant)".format(crop_prod_rel, crop_ratio_rel))
    details.append("S_crop = {}; K_roi = S_crop * K_master = {} (matches explicit shifted K to {:.3e})".format(
        mat_fmt(S_crop), mat_fmt(K_roi), roi_match))
    details.append("R = Rz(20deg) Ry(5deg) Rx(2deg) = {}; max |K_roi*R - S_crop*K_master*R| = {:.3e}; "
                   "projected pixel discrepancy max = {:.3e} px over 64 seeded points".format(
                       mat_fmt(R), eq_err, max_px_err))
    details.append("note: the identity holds for a collinear shifted/resampled crop of the master frustum (same optical centre); "
                   "it does not assert equivalence for a changed optical axis (tilt or shift-lens).")

    ok = (max_prod_rel < 1e-9 and max_ratio_rel < 1e-9
          and crop_prod_rel < 1e-9 and crop_ratio_rel < 1e-9
          and roi_match < 1e-12 and eq_err < 1e-9 and max_px_err < 1e-8)
    return ok, details


# ---------------------------------------------------------------------------
# Receipt
# ---------------------------------------------------------------------------

def build_receipt(checks):
    lines = []
    lines.append("Riemann-World(TM) independent verifier receipt (pure Python stdlib; deterministic)")
    lines.append("license: Evaluation & Non-Commercial Academic Attribution License only; non-commercial academic use; "
                 "cite Kin Cheong Yim, Riemann-World(TM), DOI placeholder 10.5281/zenodo.XXXXXXX, ORCID 0009-0005-9520-0033")
    lines.append("note: independent re-implementation of the published equations; not the production engine; measured values "
                 "need not match private benchmark receipts.")
    lines.append("")
    for no, name, passed, details in checks:
        lines.append("[{}] {:<28} {}".format(no, name, "PASS" if passed else "FAIL"))
        for d in details:
            lines.append("    " + d)
    lines.append("")
    lines.append("SUMMARY")
    for no, name, passed, details in checks:
        lines.append("  check {} {:<28} {}".format(no, name, "PASS" if passed else "FAIL"))
    overall = all(c[2] for c in checks)
    lines.append("  overall: {}".format("PASS" if overall else "FAIL"))
    return "\n".join(lines), overall


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Deterministic independent verifier for the published Riemann-World(TM) equations (pure stdlib).")
    parser.parse_args(argv)

    checks = []
    for no, name, fn in (
        (1, "radial_contraction", check_radial),
        (2, "mixed_precision_fidelity", check_mixed_precision),
        (3, "spd_gram_mechanism", check_spd),
        (4, "cayley_hyperboloid", check_cayley),
        (5, "projective_core", check_projective),
    ):
        ok, details = fn()
        checks.append((no, name, ok, details))

    body, overall = build_receipt(checks)
    digest = hashlib.sha256((body + "\n").encode("utf-8")).hexdigest()
    print(body)
    print("receipt_sha256: " + digest)
    return 0 if overall else 1


if __name__ == "__main__":
    sys.exit(main())
