#!/usr/bin/env python3
"""Four-way geodetic precision ablation — Riemann-World(TM) public verifier.

Separates the two stages that a single headline figure conflates:

  (a) FP64 origin subtraction into a local East-North-Up frame, and
  (b) the C^1 radial contraction into a bounded ball.

For each distance it reports the 3-D positional error of four representations:

  1. raw ECEF-scale coordinates truncated to bfloat16 (no origin subtraction)
  2. plain ENU metres in IEEE float16 (origin subtraction, no contraction)
  3. plain ENU metres in IEEE float32
  4. the contracted chart in IEEE float16, inverted back to metres

Pure standard library, deterministic, read-only, no network. This is an
independent re-implementation of the published equations, not the production
engine; its numbers need not reproduce the private benchmark receipts.

Licence: Evaluation & Non-Commercial Academic Attribution. Cite Kin Cheong Yim,
Riemann-World(TM), DOI placeholder 10.5281/zenodo.XXXXXXX, ORCID 0009-0005-9520-0033.
"""
import hashlib
import math
import struct

R0 = 25.0
R_EARTH = 6.378e6
N_DIRS = 4000


def f16(x):
    return struct.unpack("e", struct.pack("e", x))[0]


def f32(x):
    return struct.unpack("f", struct.pack("f", x))[0]


def bf16(x):
    """Round a float to bfloat16 by truncating the float32 significand to 8 bits."""
    b = struct.unpack("<I", struct.pack("<f", x))[0]
    b = (b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000
    return struct.unpack("<f", struct.pack("<I", b))[0]


def contract(x):
    r = math.sqrt(sum(v * v for v in x))
    if r <= R0:
        return [v / R0 for v in x]
    s = 2.0 - R0 / r
    return [s * v / r for v in x]


def invert(u):
    ru = math.sqrt(sum(v * v for v in u))
    if ru <= 1.0:
        return [R0 * v for v in u]
    s = R0 / (2.0 - ru)
    return [s * v / ru for v in u]


def directions(n):
    out = []
    for i in range(n):
        t = (i + 0.5) / n
        z = 2.0 * t - 1.0
        ph = 2.0 * math.pi * ((i * 0.6180339887498949) % 1.0)
        rr = math.sqrt(max(0.0, 1.0 - z * z))
        out.append((rr * math.cos(ph), rr * math.sin(ph), z))
    return out


def main():
    dirs = directions(N_DIRS)
    rows = []
    lines = []
    header = "d(m) | raw ECEF BF16 | ENU FP16 | ENU FP32 | contracted FP16"
    lines.append(header)
    lines.append("-" * len(header))
    for d in (0.5, 10.0, 26.0, 100.0, 1000.0, 50000.0):
        acc = [0.0, 0.0, 0.0, 0.0]
        for dx, dy, dz in dirs:
            x = (dx * d, dy * d, dz * d)
            # 1. raw ECEF-scale, no origin subtraction
            ecef = (x[0] + R_EARTH, x[1], x[2])
            q = [bf16(v) for v in ecef]
            acc[0] += sum((ecef[i] - q[i]) ** 2 for i in range(3))
            # 2. plain ENU in float16
            q = [f16(v) for v in x]
            acc[1] += sum((x[i] - q[i]) ** 2 for i in range(3))
            # 3. plain ENU in float32
            q = [f32(v) for v in x]
            acc[2] += sum((x[i] - q[i]) ** 2 for i in range(3))
            # 4. contracted chart in float16, inverted
            u = [f16(v) for v in contract(x)]
            xr = invert(u)
            acc[3] += sum((x[i] - xr[i]) ** 2 for i in range(3))
        vals = [1000.0 * math.sqrt(a / len(dirs)) for a in acc]
        rows.append((d, vals))
        lines.append("%9.1f | %16.4f | %11.4f | %11.6f | %11.4f" % (d, vals[0], vals[1], vals[2], vals[3]))

    text = "\n".join(lines)
    print("Riemann-World(TM) four-way geodetic precision ablation (3-D RMS error, millimetres)")
    print("r0 = %.1f m, R_earth = %.3e m, %d deterministic directions per distance" % (R0, R_EARTH, N_DIRS))
    print()
    print(text)
    print()
    at10 = [v for d, v in rows if d == 10.0][0]
    print("at 10 m: ENU FP16 is %.2f%% of the contracted FP16 error" % (100.0 * at10[1] / at10[3]))
    print("=> FP64 origin subtraction alone removes the planetary-scale error;")
    print("   the contraction changes 10 m precision by only a few percent.")
    print()
    receipt = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print("receipt_sha256: " + receipt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
