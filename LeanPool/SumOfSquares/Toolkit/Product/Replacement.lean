/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Product.Encoding
public import LeanPool.SumOfSquares.Toolkit.Product.SignMoments
public import LeanPool.SumOfSquares.Toolkit.Product.Young

/-!
# Replacing one coordinate by signs

For a finite probability space `(Ω, μ)` and a function `G` of one coordinate, with `e = E G`,
`b = G - e`, and `h(ε) = ∑_v √μ(v) (-1)^{ε_v} b(v)`:

* **Local replacement** (`SoS.FinProb.isSumSq_local`): for `q = 2s`, `s ≥ 2`, `a, ω > 0` with
  `a² (1 + ω)^{q-2} ≤ 1`, and `β = a (1 + 1/ω)`,
  `E_ε (e + h(ε))^q + β^q E b^q - E (e + a b)^q` is a sum of squares.

**Proof.** Average the scalar replacement polynomial (`SoS.isSumSq_replacement`)
`e^q + q a e^{q-1} b + C(q, 2) e^{q-2} b² + β^q b^q - (e + a b)^q` over the coordinate: its linear
term vanishes since `E b = 0`. Add the even moments of `e + h` (`SoS.isSumSq_sign_moment`),
`E_ε (e + h)^q - e^q - C(q, 2) e^{q-2} E b²`, using `E_ε h² = E b²`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

variable {Ω σ : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinProb Ω)

omit [DecidableEq Ω] in
theorem sum_C_μ : ∑ x, C (P.μ x) = (1 : MvPolynomial σ ℝ) := by
  rw [← map_sum, P.sum_eq_one, C_1]

omit [DecidableEq Ω] in
/-- `E b = 0` for `b = G - E G`. -/
theorem sum_C_μ_mul_sub_mean (G : Ω → MvPolynomial σ ℝ) :
    ∑ x, C (P.μ x) * (G x - P.mean G) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, P.sum_C_μ, one_mul, mean, sub_self]

/-- **Local replacement**: `E_ε (e + h(ε))^q + β^q E b^q - E (e + a b)^q` is a sum of squares, for
`e = E G`, `b = G - e`, `h(ε) = ∑_v √μ(v) (-1)^{ε_v} b(v)`, `q = 2s`, `s ≥ 2`, `a, ω > 0` with
`a² (1 + ω)^{q-2} ≤ 1`, and `β = a (1 + 1/ω)`. -/
theorem isSumSq_local (G : Ω → MvPolynomial σ ℝ) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) :
    IsSumSq (C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * ∑ ε : Ω → Bool, (P.mean G +
        ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (ε v)) * (G v - P.mean G)) ^ (2 * s) +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * ∑ x, C (P.μ x) * (G x - P.mean G) ^ (2 * s) -
      ∑ x, C (P.μ x) * (P.mean G + C a * (G x - P.mean G)) ^ (2 * s)) := by
  set e := P.mean G with hedef
  set b : Ω → MvPolynomial σ ℝ := fun x ↦ G x - e with hbdef
  have h1 := isSumSq_sign_moment P.μ P.nonneg e b s
  have h2 : IsSumSq (∑ x, C (P.μ x) * (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b x +
      C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b x ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b x ^ (2 * s) - (e + C a * b x) ^ (2 * s))) :=
    IsSumSq.sum fun x _ ↦ (isSumSq_C (P.nonneg x)).mul (isSumSq_replacement e (b x) hs ha hω h)
  have hb0 : ∑ x, C (P.μ x) * b x = 0 := P.sum_C_μ_mul_sub_mean G
  have key : ∑ x, C (P.μ x) * (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b x +
      C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b x ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b x ^ (2 * s) - (e + C a * b x) ^ (2 * s)) =
      e ^ (2 * s) + C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * ∑ x, C (P.μ x) * b x ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * ∑ x, C (P.μ x) * b x ^ (2 * s) -
      ∑ x, C (P.μ x) * (e + C a * b x) ^ (2 * s) := by
    have hx : ∀ x, C (P.μ x) * (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b x +
        C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b x ^ 2 +
        C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b x ^ (2 * s) - (e + C a * b x) ^ (2 * s)) =
        C (P.μ x) * e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * (C (P.μ x) * b x) +
        C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * (C (P.μ x) * b x ^ 2) +
        C ((a * (1 + ω⁻¹)) ^ (2 * s)) * (C (P.μ x) * b x ^ (2 * s)) -
        C (P.μ x) * (e + C a * b x) ^ (2 * s) := fun x ↦ by ring
    rw [sum_congr rfl fun x _ ↦ hx x]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, P.sum_C_μ, one_mul, hb0,
      mul_zero, add_zero]
  have h3 := h1.add h2
  rw [key] at h3
  convert h3 using 1
  ring

end FinProb

end SoS
