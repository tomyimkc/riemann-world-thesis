import Mathlib

/-!
# Log-prime positional encoding

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This module is a self-contained Mathlib companion for the positional-encoding
claims of the Riemann-World proof layer. It imports only `Mathlib` and does
not depend on `RiemannWorldMathlib`.

It proves three groups of statements:

1. Rational linear independence of the logarithms of the primes.
2. Global injectivity of a rotary encoding built from two distinct log-prime
   frequencies, contrasted with the periodicity of power-of-two Fourier
   features.
3. The exact axial-floor identity for axis-separable encodings whose
   per-axis feature vector has constant squared norm `M`.

Every theorem carries a doc comment stating what it proves and what it does
not prove. Numerical values mentioned in comments are scope notes only and
are not formalised here.
-/

noncomputable section

open scoped BigOperators

namespace RiemannWorldEncoding

/-! ## 1. Rational linear independence of log-primes -/

/-- Rational linear independence of the logarithms of the primes: for any
finite set `s` of primes and rational coefficients `g p`, if
`∑ p ∈ s, g p • Real.log p = 0`, then every `g p = 0` for `p ∈ s`.

What this proves: linear independence of the family `p ↦ Real.log p` over
`ℚ` on the subtype `Nat.Primes`, by clearing denominators, cancelling the
logarithm to a multiplicative relation among prime powers, and applying
unique prime factorization.

What it does not prove: any statement about logarithms of composite
integers, complex logarithms, or algebraic independence of log-primes; only
linear independence with rational coefficients is proved. -/
theorem linearIndependent_rat_log_primes :
    LinearIndependent ℚ (fun p : Nat.Primes => Real.log p.1) := by
  rw [linearIndependent_iff']
  intro s g hg
  classical
  set N : ℕ := ∏ i ∈ s, (g i).den with hNdef
  let k : Nat.Primes → ℤ := fun i => (g i).num * ((N / (g i).den : ℕ) : ℤ)
  have hNpos : N ≠ 0 := by
    rw [hNdef]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (g i).den_ne_zero)
  have hk_rat : ∀ i ∈ s, ((k i : ℤ) : ℚ) = (N : ℚ) * g i := by
    intro i hi
    have hdvd : (g i).den ∣ N := by
      rw [hNdef]
      exact Finset.dvd_prod_of_mem (fun j => (g j).den) hi
    have hNcast : (N : ℚ) = ((g i).den : ℚ) * ((N / (g i).den : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have hnum : ((g i).num : ℚ) = (g i) * ((g i).den : ℚ) := by
      rw [Rat.mul_den_eq_num]
    calc ((k i : ℤ) : ℚ)
        = ((g i).num : ℚ) * ((N / (g i).den : ℕ) : ℚ) := by
          simp only [k, Int.cast_mul, Int.cast_natCast]
      _ = (g i) * ((g i).den : ℚ) * ((N / (g i).den : ℕ) : ℚ) := by
          rw [hnum]
      _ = (N : ℚ) * g i := by
          rw [hNcast]
          ring
  have hgR : ∑ i ∈ s, (g i : ℝ) * Real.log (i.1 : ℝ) = 0 := by
    simpa [Rat.smul_def] using hg
  have hkR : ∀ i ∈ s, ((k i : ℤ) : ℝ) = (N : ℝ) * (g i : ℝ) := by
    intro i hi
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hk_rat i hi)
    simpa using h
  have hmul : ∑ i ∈ s, ((k i : ℤ) : ℝ) * Real.log (i.1 : ℝ) = 0 := by
    calc ∑ i ∈ s, ((k i : ℤ) : ℝ) * Real.log (i.1 : ℝ)
        = ∑ i ∈ s, (N : ℝ) * ((g i : ℝ) * Real.log (i.1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hkR i hi]
          ring
      _ = (N : ℝ) * ∑ i ∈ s, (g i : ℝ) * Real.log (i.1 : ℝ) := by
          rw [Finset.mul_sum]
      _ = 0 := by
          rw [hgR, mul_zero]
  let a : Nat.Primes → ℕ := fun i => (k i).toNat
  let b : Nat.Primes → ℕ := fun i => (-k i).toNat
  have hk_split : ∀ i, (k i : ℝ) = (a i : ℝ) - (b i : ℝ) := by
    intro i
    have h : (((k i).toNat : ℤ) - (((-k i).toNat : ℤ))) = k i := Int.toNat_sub_toNat_neg (k i)
    have h' : ((k i : ℤ) : ℝ) = (((k i).toNat : ℤ) : ℝ) - ((((-k i).toNat : ℤ)) : ℝ) := by
      rw [← Int.cast_sub, h]
    exact h'
  have hsub : ∑ i ∈ s, (((a i : ℝ) - (b i : ℝ)) * Real.log (i.1 : ℝ)) = 0 := by
    calc ∑ i ∈ s, (((a i : ℝ) - (b i : ℝ)) * Real.log (i.1 : ℝ))
        = ∑ i ∈ s, ((k i : ℝ) * Real.log (i.1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hk_split i]
      _ = 0 := hmul
  have hsum_split :
      ∑ i ∈ s, (a i : ℝ) * Real.log (i.1 : ℝ) =
        ∑ i ∈ s, (b i : ℝ) * Real.log (i.1 : ℝ) := by
    have h := hsub
    rw [Finset.sum_congr rfl (fun i _ => sub_mul (a i : ℝ) (b i : ℝ) (Real.log (i.1 : ℝ)))] at h
    rw [Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  let A : ℕ := ∏ i ∈ s, i.1 ^ a i
  let B : ℕ := ∏ i ∈ s, i.1 ^ b i
  have hlogA : Real.log (A : ℝ) = ∑ i ∈ s, (a i : ℝ) * Real.log (i.1 : ℝ) := by
    have hAcast : (A : ℝ) = ∏ i ∈ s, (i.1 : ℝ) ^ a i := by
      simp only [A, Nat.cast_prod, Nat.cast_pow]
    rw [hAcast, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Real.log_pow]
    · intro i hi
      exact pow_ne_zero _ (by exact_mod_cast i.2.ne_zero)
  have hlogB : Real.log (B : ℝ) = ∑ i ∈ s, (b i : ℝ) * Real.log (i.1 : ℝ) := by
    have hBcast : (B : ℝ) = ∏ i ∈ s, (i.1 : ℝ) ^ b i := by
      simp only [B, Nat.cast_prod, Nat.cast_pow]
    rw [hBcast, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Real.log_pow]
    · intro i hi
      exact pow_ne_zero _ (by exact_mod_cast i.2.ne_zero)
  have hApos : (0 : ℝ) < (A : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    simp only [A]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ i.2.ne_zero)
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    simp only [B]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ i.2.ne_zero)
  have hlog_eq : Real.log (A : ℝ) = Real.log (B : ℝ) := by
    rw [hlogA, hlogB]
    exact hsum_split
  have hAB_real : (A : ℝ) = (B : ℝ) := Real.log_injOn_pos hApos hBpos hlog_eq
  have hAB : A = B := by exact_mod_cast hAB_real
  have hfac : A.factorization = B.factorization := congrArg Nat.factorization hAB
  have hfacA : ∀ p ∈ s, A.factorization p.1 = a p := by
    intro p hp
    have hne : ∀ i ∈ s, i.1 ^ a i ≠ 0 := fun i _ => pow_ne_zero _ i.2.ne_zero
    have h1 : A.factorization = ∑ i ∈ s, (i.1 ^ a i).factorization := by
      simpa [A] using Nat.factorization_prod (S := s) (g := fun i => i.1 ^ a i) hne
    have h2 : (∑ i ∈ s, (i.1 ^ a i).factorization) p.1 =
        ∑ i ∈ s, (i.1 ^ a i).factorization p.1 := by simp
    have h3 : ∑ i ∈ s, (i.1 ^ a i).factorization p.1 = a p := by
      have hterm : ∀ i ∈ s, (i.1 ^ a i).factorization p.1 = if i = p then a i else 0 := by
        intro i hi
        rw [Nat.factorization_pow, Nat.Prime.factorization i.2]
        simp [Finsupp.single_apply, Nat.Primes.coe_nat_inj]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_eq_single p]
      · simp
      · intro i hi hip
        simp [hip]
      · intro hnp
        exact absurd hp hnp
    exact (congrArg (fun f : ℕ →₀ ℕ => f p.1) h1).trans (h2.trans h3)
  have hfacB : ∀ p ∈ s, B.factorization p.1 = b p := by
    intro p hp
    have hne : ∀ i ∈ s, i.1 ^ b i ≠ 0 := fun i _ => pow_ne_zero _ i.2.ne_zero
    have h1 : B.factorization = ∑ i ∈ s, (i.1 ^ b i).factorization := by
      simpa [B] using Nat.factorization_prod (S := s) (g := fun i => i.1 ^ b i) hne
    have h2 : (∑ i ∈ s, (i.1 ^ b i).factorization) p.1 =
        ∑ i ∈ s, (i.1 ^ b i).factorization p.1 := by simp
    have h3 : ∑ i ∈ s, (i.1 ^ b i).factorization p.1 = b p := by
      have hterm : ∀ i ∈ s, (i.1 ^ b i).factorization p.1 = if i = p then b i else 0 := by
        intro i hi
        rw [Nat.factorization_pow, Nat.Prime.factorization i.2]
        simp [Finsupp.single_apply, Nat.Primes.coe_nat_inj]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_eq_single p]
      · simp
      · intro i hi hip
        simp [hip]
      · intro hnp
        exact absurd hp hnp
    exact (congrArg (fun f : ℕ →₀ ℕ => f p.1) h1).trans (h2.trans h3)
  intro p hp
  have hap : a p = b p := by
    rw [← hfacA p hp, ← hfacB p hp, hfac]
  have hkp : k p = 0 := by
    have hk_eq : k p = (a p : ℤ) - (b p : ℤ) := by
      simp [a, b]
    rw [hk_eq, hap, sub_self]
  have hNg : (N : ℚ) * g p = 0 := by
    rw [← hk_rat p hp, hkp]
    simp
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos
  exact (mul_eq_zero.mp hNg).resolve_left hNq


/-! ## 2. Rotary encoding with two log-prime frequencies -/

/-- Periodicity helper: if `Real.cos a = Real.cos b` and
`Real.sin a = Real.sin b`, then `a` and `b` differ by an integer multiple
of `2 * Real.pi`.

What this proves: the angle difference is an integer multiple of `2π`,
through equality of complex exponentials and
`Complex.exp_eq_exp_iff_exists_int`. What it does not prove: anything about
the converse or about general real periods. -/
lemma exists_int_sub_eq_of_cos_sin_eq {a b : ℝ}
    (hcos : Real.cos a = Real.cos b) (hsin : Real.sin a = Real.sin b) :
    ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  have hz : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  refine ⟨n, ?_⟩
  have hcast : ((a : ℂ) * Complex.I) =
      ((b : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
    rw [hn]
    ring
  have hcomplex : (a : ℂ) = (b : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ)) :=
    mul_right_cancel₀ Complex.I_ne_zero hcast
  have hreal : (a : ℂ) = ((b + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    exact hcomplex
  exact Complex.ofReal_injective hreal

/-- Any integer relation between two distinct log-primes is trivial: if
`m * Real.log p = n * Real.log q` for integers `m, n` and distinct primes
`p, q`, then `m = 0` and `n = 0`.

What this proves: the two-term integer case, derived from
`linearIndependent_rat_log_primes`. What it does not prove: relations among
three or more log-primes, which are covered by the general linear
independence theorem instead. -/
lemma log_int_relation_eq_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {m n : ℤ} (h : (m : ℝ) * Real.log p = (n : ℝ) * Real.log q) :
    m = 0 ∧ n = 0 := by
  let P : Nat.Primes := ⟨p, hp⟩
  let Q : Nat.Primes := ⟨q, hq⟩
  have hPQ : P ≠ Q := by
    intro hEq
    exact hpq (congrArg Subtype.val hEq)
  let g : Nat.Primes → ℚ := fun i =>
    if i = P then (m : ℚ) else if i = Q then -(n : ℚ) else 0
  have hP : g P = (m : ℚ) := by simp [g]
  have hQ : g Q = -(n : ℚ) := by simp [g, hPQ.symm]
  have hsum : ∑ i ∈ ({P, Q} : Finset Nat.Primes), g i • Real.log (i.1 : ℝ) = 0 := by
    rw [Finset.sum_pair hPQ, hP, hQ]
    rw [Rat.smul_def, Rat.smul_def]
    push_cast
    rw [h]
    ring
  have hg0 := (linearIndependent_iff'.mp linearIndependent_rat_log_primes)
    ({P, Q} : Finset Nat.Primes) g hsum
  have hm : (m : ℚ) = 0 := by
    have hmem : P ∈ ({P, Q} : Finset Nat.Primes) := by simp
    have := hg0 P hmem
    simpa [hP] using this
  have hn : (n : ℚ) = 0 := by
    have hmem : Q ∈ ({P, Q} : Finset Nat.Primes) := by simp
    have hneg : -((n : ℚ)) = 0 := by
      have := hg0 Q hmem
      simpa [hQ] using this
    exact neg_eq_zero.mp hneg
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩

/-- Per-axis rotary injectivity for any two distinct primes: the map
`t ↦ ((cos (log p * t), sin (log p * t)), (cos (log q * t), sin (log q * t)))`
is injective on all of `ℝ`.

What this proves: global injectivity for two distinct log-prime frequencies,
because an equality in both pairs forces the angle difference to be an
integer multiple of `2π` at both frequencies, and the ratio of those
multiples would be rational, contradicting
`log_int_relation_eq_zero`. What it does not prove: injectivity for a
single frequency, or finite-precision behaviour. -/
theorem injective_rot_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Injective (fun t : ℝ =>
      ((Real.cos (Real.log p * t), Real.sin (Real.log p * t)),
       (Real.cos (Real.log q * t), Real.sin (Real.log q * t)))) := by
  intro a b hab
  have houter : (Real.cos (Real.log p * a), Real.sin (Real.log p * a)) =
      (Real.cos (Real.log p * b), Real.sin (Real.log p * b)) := congrArg Prod.fst hab
  have hinner : (Real.cos (Real.log q * a), Real.sin (Real.log q * a)) =
      (Real.cos (Real.log q * b), Real.sin (Real.log q * b)) := congrArg Prod.snd hab
  rw [Prod.mk.injEq] at houter hinner
  obtain ⟨hcos1, hsin1⟩ := houter
  obtain ⟨hcos2, hsin2⟩ := hinner
  obtain ⟨n, hn⟩ := exists_int_sub_eq_of_cos_sin_eq hcos1 hsin1
  obtain ⟨m, hm⟩ := exists_int_sub_eq_of_cos_sin_eq hcos2 hsin2
  have hnp : Real.log p * (a - b) = (n : ℝ) * (2 * Real.pi) := by
    linear_combination hn
  have hmq : Real.log q * (a - b) = (m : ℝ) * (2 * Real.pi) := by
    linear_combination hm
  by_contra hne
  have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hlp : Real.log p ≠ 0 := hp.log_ne_zero
  have hlq : Real.log q ≠ 0 := hq.log_ne_zero
  have hn0 : n ≠ 0 := by
    intro hnz
    rw [hnz] at hnp
    simp only [Int.cast_zero, zero_mul] at hnp
    exact (mul_ne_zero hlp hdiff) hnp
  have hm0 : m ≠ 0 := by
    intro hmz
    rw [hmz] at hmq
    simp only [Int.cast_zero, zero_mul] at hmq
    exact (mul_ne_zero hlq hdiff) hmq
  have h3 : (Real.log q * (n : ℝ)) * (2 * Real.pi) =
      (Real.log p * (m : ℝ)) * (2 * Real.pi) := by
    have h1 : Real.log q * (Real.log p * (a - b)) =
        (Real.log q * (n : ℝ)) * (2 * Real.pi) := by
      rw [hnp]
      ring
    have h2 : Real.log p * (Real.log q * (a - b)) =
        (Real.log p * (m : ℝ)) * (2 * Real.pi) := by
      rw [hmq]
      ring
    rw [← h1, ← h2]
    ring
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h3' : Real.log q * (n : ℝ) = Real.log p * (m : ℝ) :=
    mul_right_cancel₀ hpi h3
  have hrel : (m : ℝ) * Real.log p = (n : ℝ) * Real.log q := by
    rw [mul_comm (m : ℝ), mul_comm (n : ℝ)]
    exact h3'.symm
  obtain ⟨-, hnz⟩ := log_int_relation_eq_zero hp hq hpq hrel
  exact hn0 hnz

/-- The per-axis four-feature rotary vector with log-prime frequencies
`Real.log 2` and `Real.log 3`:
`t ↦ ((cos (log 2 * t), sin (log 2 * t)), (cos (log 3 * t), sin (log 3 * t)))`.

This is a definition, not a theorem. -/
def logPrimeRot (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((Real.cos (Real.log 2 * t), Real.sin (Real.log 2 * t)),
   (Real.cos (Real.log 3 * t), Real.sin (Real.log 3 * t)))

/-- Per-axis injectivity of `logPrimeRot`: with the two distinct log-prime
frequencies `Real.log 2` and `Real.log 3`, the rotary pair does not repeat
anywhere on `ℝ`.

What this proves: `logPrimeRot` is injective on all of `ℝ`. What it does
not prove: injectivity of any finite-precision implementation, or
injectivity of a rotary encoding that uses only one frequency. -/
theorem logPrimeRot_injective : Function.Injective logPrimeRot := by
  intro a b hab
  exact injective_rot_two_primes Nat.prime_two Nat.prime_three (by norm_num) hab

/-- The 3-D log-prime positional encoding: apply `logPrimeRot` to each of
the three coordinates independently, so a point `x : Fin 3 → ℝ` is encoded
by three four-feature rotary blocks.

This is a definition, not a theorem. -/
def logPrimePE3 (x : Fin 3 → ℝ) : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) :=
  fun a => logPrimeRot (x a)

/-- Global injectivity of the log-prime 3-D positional encoding on all of
`ℝ³`.

What this proves: `logPrimePE3` is injective on `Fin 3 → ℝ`, so distinct
3-D inputs produce distinct encodings everywhere, not merely on a bounded
region. What it does not prove: Lipschitz bounds, conditioning, or
finite-precision separation of nearby inputs. -/
theorem logPrimePE3_injective : Function.Injective logPrimePE3 := by
  intro x y hxy
  funext a
  apply logPrimeRot_injective
  exact congrFun hxy a

/-- The power-of-two Fourier feature map at scale `k`, with frequency
`2 ^ k`: `(t, k) ↦ (cos (2^k * t), sin (2^k * t))`.

This is a definition, not a theorem. -/
def pow2FourierFE (t : ℝ) : ℕ → ℝ × ℝ :=
  fun k => (Real.cos ((2 : ℝ) ^ k * t), Real.sin ((2 : ℝ) ^ k * t))

/-- Every power-of-two Fourier feature is periodic with the explicit period
`2 * Real.pi`: `pow2FourierFE (t + 2π) = pow2FourierFE t`.

What this proves: `2π` is a period of the whole family of power-of-two
features. What it does not prove: that `2π` is the minimal period, or any
statement about the log-prime encoding. -/
theorem pow2FourierFE_add_two_pi (t : ℝ) :
    pow2FourierFE (t + 2 * Real.pi) = pow2FourierFE t := by
  funext k
  unfold pow2FourierFE
  have hcast : (2 : ℝ) ^ k * (t + 2 * Real.pi) =
      (2 : ℝ) ^ k * t + (((2 : ℤ) ^ k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hcast]
  simp only [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The power-of-two Fourier feature map is `2π`-periodic.

What this proves: the function-level form of `pow2FourierFE_add_two_pi`.
What it does not prove: minimality of the period. -/
theorem pow2FourierFE_periodic : Function.Periodic pow2FourierFE (2 * Real.pi) :=
  pow2FourierFE_add_two_pi

/-- Contrast with the log-prime encoding: the power-of-two Fourier feature
map is not injective on `ℝ`, because `0` and `2 * Real.pi` give the same
features.

What this proves: non-injectivity of `pow2FourierFE` on `ℝ`, witnessed by
`0` and `2π`. What it does not prove: a quantitative aliasing bound for a
particular finite scale cut-off. -/
theorem pow2FourierFE_not_injective : ¬ Function.Injective pow2FourierFE := by
  intro hinj
  have hEq : pow2FourierFE (2 * Real.pi) = pow2FourierFE 0 := by
    simpa using pow2FourierFE_add_two_pi 0
  have hzero := hinj hEq
  have hpos : 0 < Real.pi := Real.pi_pos
  linarith


/-! ## 3. Exact axial-floor identity for separable encodings -/

/-- One-dimensional inner product on `Fin n → ℝ`, the feature space of a
single axis. This is a definition, not a theorem. -/
def inner1D {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

/-- Squared Euclidean norm of a single-axis feature vector. This is a
definition, not a theorem. -/
def normSq1D {n : ℕ} (u : Fin n → ℝ) : ℝ := inner1D u u

/-- Inner product on the concatenated three-axis feature space
`Fin 3 → Fin n → ℝ`: sum the products over the three axis blocks and the
`n` features of each block. This is a definition, not a theorem. -/
def inner3D {n : ℕ} (u v : Fin 3 → Fin n → ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ i : Fin n, u a i * v a i

/-- The axis-separable 3-D encoding `PE(x,y,z) = [φ(x); φ(y); φ(z)]`:
coordinate `a` of a point `x : Fin 3 → ℝ` is mapped by the same per-axis
feature map `f : ℝ → Fin n → ℝ`. This is a definition, not a theorem. -/
def sepPE {n : ℕ} (f : ℝ → Fin n → ℝ) (x : Fin 3 → ℝ) : Fin 3 → Fin n → ℝ :=
  fun a i => f (x a) i

/-- Normalized autocorrelation of the axis-separable encoding between the
base point `x` and the shifted point `x + d`:
`⟨PE x, PE (x + d)⟩ / ⟨PE x, PE x⟩`. For a per-axis squared norm `M > 0`
the denominator equals `3 M`. This is a definition, not a theorem. -/
def normAutocorr3D {n : ℕ} (f : ℝ → Fin n → ℝ) (x d : Fin 3 → ℝ) : ℝ :=
  inner3D (sepPE f x) (sepPE f (x + d)) / inner3D (sepPE f x) (sepPE f x)

/-- One-dimensional normalized correlation of the per-axis feature map `f`
at base point `t` and shift `Δ`, normalized by the per-axis squared norm
`M`: `C₁D(t, Δ) = ⟨φ(t), φ(t + Δ)⟩ / M`. The constancy of the per-axis
squared norm is a separate hypothesis (`∀ t, normSq1D (f t) = M`) used by
the theorems below; it is not built into this definition. This is a
definition, not a theorem. -/
def corr1D {n : ℕ} (f : ℝ → Fin n → ℝ) (M t Δ : ℝ) : ℝ :=
  inner1D (f t) (f (t + Δ)) / M

/-- Unfolding lemma for the 3-D inner product of two separable encodings:
the inner product splits into a sum over the three axes of one-dimensional
inner products.

What this proves: the separable inner product decomposes axis by axis.
What it does not prove: any autocorrelation identity, or the value of the
one-dimensional inner products. -/
lemma inner3D_sepPE_shift {n : ℕ} (f : ℝ → Fin n → ℝ) (x d : Fin 3 → ℝ) :
    inner3D (sepPE f x) (sepPE f (x + d)) =
      ∑ a : Fin 3, inner1D (f (x a)) (f (x a + d a)) := by
  unfold inner3D inner1D sepPE
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  simp [Pi.add_apply]

/-- Squared norm of a separable encoding equals the sum of the three
per-axis squared norms.

What this proves: the decomposition of the squared norm only. What it does
not prove: that the per-axis squared norms are equal or constant. -/
lemma inner3D_sepPE_self_sum {n : ℕ} (f : ℝ → Fin n → ℝ) (x : Fin 3 → ℝ) :
    inner3D (sepPE f x) (sepPE f x) = ∑ a : Fin 3, normSq1D (f (x a)) := by
  simp only [inner3D, inner1D, normSq1D, sepPE]

/-- If the per-axis feature vector has constant squared norm `M`, then the
squared norm of the separable 3-D encoding is `3 M`.

What this proves: the denominator of `normAutocorr3D` equals `3 M` under
the norm hypothesis `hf`. What it does not prove: the sign or size of
`M`; positivity `0 < M` is assumed separately where a division by `M`
is used. -/
lemma inner3D_sepPE_self {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (x : Fin 3 → ℝ) :
    inner3D (sepPE f x) (sepPE f x) = 3 * M := by
  rw [inner3D_sepPE_self_sum, Fin.sum_univ_three]
  rw [hf (x 0), hf (x 1), hf (x 2)]
  ring

/-- Axial-shift decomposition: shifting by `Δ` along a single axis `a`
leaves the other two axis blocks unchanged, so exactly one of the three
one-dimensional correlations changes while the other two contribute their
full squared norm `M`. The numerator splits as
`⟨φ(x a), φ(x a + Δ)⟩ + 2 M`.

What this proves: the numerator decomposition under the constant-norm
hypothesis. What it does not prove: the normalized identity itself, which
is `normAutocorr3D_axial`. -/
lemma sum_axial_shift {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (x : Fin 3 → ℝ) (a : Fin 3) (Δ : ℝ) :
    ∑ b : Fin 3, inner1D (f (x b)) (f (x b + (Pi.single a Δ : Fin 3 → ℝ) b)) =
      inner1D (f (x a)) (f (x a + Δ)) + 2 * M := by
  have hself : ∀ b, inner1D (f (x b)) (f (x b)) = M := fun b => hf (x b)
  rw [Fin.sum_univ_three]
  fin_cases a <;> simp [hself] <;> ring

/-- Exact axial-floor identity for axis-separable encodings. For an
axis-separable encoding `PE(x,y,z) = [φ(x); φ(y); φ(z)]` whose per-axis
feature vector has constant squared norm `M > 0`, the normalized
autocorrelation at base point `x` with a shift by `Δ` along the single
axis `a` satisfies exactly

`C(Δ e_a) = 2/3 + (1/3) · C₁D(x a, Δ)`,

where `C₁D(t, Δ) = ⟨φ(t), φ(t + Δ)⟩ / M` and `e_a` is the unit shift
along axis `a` (`Pi.single a Δ`).

At the origin with `a = 0` this is the stated form
`C(Δ,0,0) = 2/3 + (1/3) · C₁D(Δ)` of `normAutocorr3D_axial_origin`,
where `C₁D(Δ) = corr1D f M 0 Δ`. The identity is pointwise in the base
coordinate `x a`; when that coordinate is `0` the one-dimensional
correlation is written simply `C₁D(Δ)`.

What this proves: the exact rational identity for every finite feature
dimension `n`, every per-axis map with constant squared norm `M > 0`,
every base point and every axis, with no approximation. What it does not
prove: any numerical sidelobe value, any statement about non-separable
encodings, or finite-precision behaviour. In particular, suppressing axial
sidelobes below `2/3` requires non-separable 3-D wavevectors; that
non-separable claim is not formalised here. For this separable form the
two unchanged axes always contribute their full norm and hence the exact
`2/3` baseline. -/
theorem normAutocorr3D_axial {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (hM : 0 < M)
    (x : Fin 3 → ℝ) (a : Fin 3) (Δ : ℝ) :
    normAutocorr3D f x (Pi.single a Δ) =
      2 / 3 + (1 / 3) * corr1D f M (x a) Δ := by
  unfold normAutocorr3D corr1D
  rw [inner3D_sepPE_shift, inner3D_sepPE_self f hf x, sum_axial_shift f hf x a Δ]
  have hM0 : M ≠ 0 := ne_of_gt hM
  field_simp [hM0]
  ring

/-- Origin form of the axial-floor identity: at the origin, a shift by `Δ`
along axis `a` gives `C(Δ e_a) = 2/3 + (1/3) · C₁D(Δ)` with
`C₁D(Δ) = corr1D f M 0 Δ`.

What this proves: the axis-symmetric origin statement, for any axis `a`.
What it does not prove: any numerical value of `C₁D(Δ)` or `C(Δ e_a)`. -/
theorem normAutocorr3D_axial_origin {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (hM : 0 < M)
    (a : Fin 3) (Δ : ℝ) :
    normAutocorr3D f (fun _ : Fin 3 => (0 : ℝ)) (Pi.single a Δ) =
      2 / 3 + (1 / 3) * corr1D f M 0 Δ := by
  have h := normAutocorr3D_axial f hf hM (fun _ : Fin 3 => (0 : ℝ)) a Δ
  simpa using h

/-- Exact diagonal identity for axis-separable encodings: at a base point
whose three coordinates are equal to `t`, a shift by `Δ` along all three
axes gives `C(Δ,Δ,Δ) = C₁D(t, Δ)` with `C₁D(t, Δ) = corr1D f M t Δ`.

What this proves: the diagonal normalized autocorrelation equals the
one-dimensional normalized correlation when all three axis coordinates
agree. What it does not prove: any numerical diagonal peak, or the axial
identity (which is `normAutocorr3D_axial`). -/
theorem normAutocorr3D_diagonal {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (hM : 0 < M) (t Δ : ℝ) :
    normAutocorr3D f (fun _ : Fin 3 => t) (fun _ : Fin 3 => Δ) =
      corr1D f M t Δ := by
  unfold normAutocorr3D corr1D
  rw [inner3D_sepPE_shift, inner3D_sepPE_self f hf (fun _ : Fin 3 => t)]
  rw [Fin.sum_univ_three]
  have hM0 : M ≠ 0 := ne_of_gt hM
  field_simp [hM0]
  ring

/-- Origin form of the diagonal identity: from the origin, a diagonal shift
`(Δ,Δ,Δ)` gives `C(Δ,Δ,Δ) = C₁D(Δ)` with `C₁D(Δ) = corr1D f M 0 Δ`.

What this proves: the diagonal identity at the origin only. What it does
not prove: the axial identity or any measured value. -/
theorem normAutocorr3D_diagonal_origin {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (hM : 0 < M) (Δ : ℝ) :
    normAutocorr3D f (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => Δ) =
      corr1D f M 0 Δ := by
  have h := normAutocorr3D_diagonal f hf hM 0 Δ
  simpa using h

/-- Axial floor when the one-dimensional correlation is nonnegative: if
`0 ≤ C₁D(x a, Δ)`, then `C(Δ e_a) = 2/3 + (1/3) · C₁D(x a, Δ) ≥ 2/3`.

What this proves: the conditional lower bound `2/3` on the axial
correlation from the exact identity. What it does not prove: that
`C₁D` is nonnegative for a particular encoding; the hypothesis
`0 ≤ corr1D f M (x a) Δ` is assumed explicitly. -/
theorem axial_ge_two_thirds {n : ℕ} (f : ℝ → Fin n → ℝ) {M : ℝ}
    (hf : ∀ t, normSq1D (f t) = M) (hM : 0 < M)
    (x : Fin 3 → ℝ) (a : Fin 3) (Δ : ℝ) (hcorr : 0 ≤ corr1D f M (x a) Δ) :
    2 / 3 ≤ normAutocorr3D f x (Pi.single a Δ) := by
  rw [normAutocorr3D_axial f hf hM x a Δ]
  linarith

/-- Arithmetic scope note for the measured diagonal peak `0.2003`:
substituting `C₁D = 0.2003 = 2003/10000` into `2/3 + (1/3) · C₁D` gives
exactly `22003/30000`, which is approximately `0.7334` and lies inside
the measured axial range `0.72` to `0.76`.

What this proves: the rational arithmetic of the prediction only. What it
does not prove: the measured diagonal peak, the measured axial range, or
any measurement claim; those are not formalised in this module and this
theorem is an arithmetic illustration attached to the identity above. -/
theorem axial_prediction_from_diagonal_rational :
    (2 / 3 : ℚ) + (1 / 3) * (2003 / 10000) = 22003 / 30000 := by
  norm_num

end RiemannWorldEncoding
