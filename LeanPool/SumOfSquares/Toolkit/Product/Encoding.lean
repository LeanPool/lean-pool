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

public import LeanPool.SumOfSquares.Toolkit.Product.Space

/-!
# Encoding a coordinate by signs

For a finite probability space `(Ω, μ)` (`SoS.FinProb`), a function `u` of one coordinate is
encoded by `|Ω|` independent uniform signs `ε : Ω → Bool`:
`(R u)(ε) = E u + ∑_v √μ(v) (-1)^{ε_v} (u(v) - E u)`. It has the same mean and the same second
moments as `u`, and its odd central moments vanish.

The hybrid space has coordinates `(x, ε) ∈ Ω × (Ω → Bool)`, with weights `μ(x) 2^{-|Ω|}`
(`SoS.FinProb.hw`). A kernel on `Ω` acts on the first component (`SoS.FinProb.lift`), and the
encoding, followed by cube noise `θ`, is the kernel
`μ(w) + θ ∑_v √μ(v) (-1)^{ε_v} ([v = w] - μ(w))` (`SoS.FinProb.kEnc`).

* `SoS.FinProb.sum_kT_mul`, `SoS.FinProb.sum_kL_mul`, `SoS.FinProb.sum_kEnc_mul`: the three
  kernels applied to a function `G` of one coordinate, with `e = E G` and `b = G - e`:
  `e + ρ b(x)`, `b(x)`, and `e + θ ∑_v √μ(v) (-1)^{ε_v} b(v)`.
* `SoS.FinProb.sum_hw_fst`, `SoS.FinProb.sum_hw_snd`: averages over the hybrid coordinate of a
  function of one component; `SoS.FinProb.avg_hw`: the average over the hybrid space
  `(Ω × (Ω → Bool))^ι`, as an average over `x ∈ Ω^ι` of a uniform sum over the signs.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω σ : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinProb Ω)

/-- The weight `μ(x) 2^{-|Ω|}` of a hybrid coordinate `(x, ε)`. -/
noncomputable def hw (a : Ω × (Ω → Bool)) : ℝ := P.μ a.1 * (2 ^ Fintype.card Ω : ℝ)⁻¹

/-- A kernel on `Ω`, acting on the first component of a hybrid coordinate. -/
def lift (k : Ω → Ω → ℝ) (a : Ω × (Ω → Bool)) (w : Ω) : ℝ := k a.1 w

/-- The encoding of a coordinate by signs, followed by cube noise `θ`:
`μ(w) + θ ∑_v √μ(v) (-1)^{ε_v} ([v = w] - μ(w))`. -/
noncomputable def kEnc (θ : ℝ) (a : Ω × (Ω → Bool)) (w : Ω) : ℝ :=
  P.μ w + θ * ∑ v, Real.sqrt (P.μ v) * Cube.sgn (a.2 v) * P.kL v w

omit [DecidableEq Ω] in
theorem hw_nonneg (a : Ω × (Ω → Bool)) : 0 ≤ P.hw a :=
  mul_nonneg (P.nonneg _) (by positivity)

/-- An average over the hybrid coordinate of a function of the first component. -/
theorem sum_hw_fst (F : Ω → MvPolynomial σ ℝ) :
    ∑ a : Ω × (Ω → Bool), C (P.hw a) * F a.1 = ∑ x, C (P.μ x) * F x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [hw, map_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  have h : ((2 ^ Fintype.card Ω : ℕ) : MvPolynomial σ ℝ) * C (2 ^ Fintype.card Ω : ℝ)⁻¹ = 1 := by
    rw [← map_natCast C, ← C_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), C_1]
  linear_combination (C (P.μ x) * F x) * h

/-- An average over the hybrid coordinate of a function of the signs. -/
theorem sum_hw_snd (H : (Ω → Bool) → MvPolynomial σ ℝ) :
    ∑ a : Ω × (Ω → Bool), C (P.hw a) * H a.2 =
      C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * ∑ ε, H ε := by
  rw [Fintype.sum_prod_type, mul_sum]
  simp only [hw, map_mul, mul_assoc, ← mul_sum]
  rw [← sum_mul, ← map_sum, P.sum_eq_one, C_1, one_mul]

/-- The hybrid weights sum to `1`. -/
theorem sum_hw : ∑ a : Ω × (Ω → Bool), P.hw a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : Ω, ∑ ε : Ω → Bool, P.hw (x, ε) = P.μ x := fun x ↦ by
    simp only [hw, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
  simp only [h, P.sum_eq_one]

/-- `E G = ∑_v μ(v) G(v)`. -/
noncomputable def mean (G : Ω → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := ∑ v, C (P.μ v) * G v

/-- The noise kernel applied to `G`: `e + ρ b(x)`. -/
theorem sum_kT_mul (ρ : ℝ) (G : Ω → MvPolynomial σ ℝ) (x : Ω) :
    ∑ v, C (P.kT ρ x v) * G v = P.mean G + C ρ * (G x - P.mean G) := by
  simp only [kT, kAvg, kL, kId, mean, map_add, map_mul, map_sub, add_mul, sum_add_distrib]
  simp only [mul_sub, sub_mul, sum_sub_distrib, apply_ite C, map_one, map_zero, ite_mul,
    zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, mul_sum]
  ring_nf

/-- `Lᵢ` applied to `G`: `b(x) = G(x) - E G`. -/
theorem sum_kL_mul (G : Ω → MvPolynomial σ ℝ) (x : Ω) :
    ∑ v, C (P.kL x v) * G v = G x - P.mean G := by
  simp only [kL, kId, mean, map_sub, sub_mul, sum_sub_distrib, apply_ite C, map_one, map_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- The encoding applied to `G`: `e + θ ∑_v √μ(v) (-1)^{ε_v} b(v)`. -/
theorem sum_kEnc_mul (θ : ℝ) (G : Ω → MvPolynomial σ ℝ) (ε : Ω → Bool) (x : Ω) :
    ∑ v, C (P.kEnc θ (x, ε) v) * G v = P.mean G +
      C θ * ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (ε v)) * (G v - P.mean G) := by
  have h : ∀ v, C (P.kEnc θ (x, ε) v) * G v = C (P.μ v) * G v + C θ *
      ∑ u, C (Real.sqrt (P.μ u) * Cube.sgn (ε u)) * (C (P.kL u v) * G v) := fun v ↦ by
    simp only [kEnc, map_add, map_mul, map_sum, add_mul, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun u _ ↦ by ring
  rw [sum_congr rfl fun v _ ↦ h v, sum_add_distrib, ← mul_sum]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sum, P.sum_kL_mul]

/-- The hybrid average splits into an average over the points `x` and a uniform sum over the
signs `ε`. -/
theorem avg_hw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Ω × (Ω → Bool)) → MvPolynomial σ ℝ) :
    avg P.hw F = P.expect fun x ↦ C (((2 ^ Fintype.card Ω : ℝ)⁻¹) ^ Fintype.card ι) *
      ∑ ε : ι → Ω → Bool, F fun i ↦ (x i, ε i) := by
  rw [avg, ← (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Ω) (fun _ ↦ Ω → Bool)).symm.sum_comp,
    Fintype.sum_prod_type, expect, avg]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun ε _ ↦ ?_
  change C (∏ i, P.hw (x i, ε i)) * F (fun i ↦ (x i, ε i)) = _
  simp only [hw, prod_mul_distrib, prod_const, card_univ, map_mul]
  ring

end FinProb

end SoS
