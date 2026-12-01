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

public import LeanPool.SumOfSquares.Facts
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Mean, covariance, and variance of a pseudo-expectation

Pseudo-moments of a pseudo-expectation `L` in the indeterminates `x = (xᵢ)_{i ∈ ι}`.

* The mean `L.mean = L x`, the second moment `L.secondMoment = L x xᵀ`, the covariance
  `L.cov = M - μ μᵀ`, and the variance `L.var f = L (f²) - (L f)²`. For `ℓ ≥ 2`, `M ≥ 0` and
  `Σ ≥ 0` (`SoS.PseudoExpectation.posSemidef_cov`); `Var f ≥ 0` for `2 deg f ≤ ℓ`.
* The weighted variance `L.weightedVar r f = L (r f²) - L (r f)² / L r`. For `L r > 0` it is `L r`
  times the variance under the reweighting `g ↦ L (r g) / L r`
  (`SoS.PseudoExpectation.weightedVar_eq_mul_var`).

**Proof sketch.** `M ≥ 0` and `Σ ≥ 0` are `L ((∑ cᵢ xᵢ)²) ≥ 0` and `Var (∑ cᵢ xᵢ) ≥ 0`. The rest is
linearity.

## References

* [B. Barak, J. A. Kelner, and D. Steurer, *Dictionary learning and tensor decomposition via the
  sum-of-squares method*][BKS15]
* [B. Barak and D. Steurer, *Proofs, beliefs, and algorithms through the lens of
  sum-of-squares*][BS16]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix

namespace PseudoExpectation

variable {ι : Type*} {ℓ : ℕ}

variable (L : PseudoExpectation ι ℓ)

/-! ### Pseudo-moments -/

/-- The pseudo-mean `μ = L x`. -/
noncomputable def mean : ι → ℝ := fun a ↦ L (X a)

/-- The pseudo-second moment `M = L x xᵀ`. -/
noncomputable def secondMoment : Matrix ι ι ℝ := Matrix.of fun a b ↦ L (X a * X b)

/-- The pseudo-covariance `Σ = M - μ μᵀ`. -/
noncomputable def cov : Matrix ι ι ℝ := L.secondMoment - vecMulVec L.mean L.mean

/-- The pseudo-variance `L (f²) - (L f)²`. -/
noncomputable def var (f : MvPolynomial ι ℝ) : ℝ := L (f ^ 2) - L f ^ 2

/-- The weighted variance `L (r f²) - L (r f)² / L r`: for a sum of squares `r` with `L r > 0`,
`L r` times the variance of `f` under the reweighting `g ↦ L (r g) / L r`
(`SoS.PseudoExpectation.weightedVar_eq_mul_var`). -/
noncomputable def weightedVar (r f : MvPolynomial ι ℝ) : ℝ := L (r * f ^ 2) - L (r * f) ^ 2 / L r

/-- `Σᵢⱼ = L (xᵢ xⱼ) - L xᵢ L xⱼ`. -/
theorem cov_apply (i j : ι) : L.cov i j = L (X i * X j) - L (X i) * L (X j) := by
  simp [cov, secondMoment, mean, vecMulVec_apply]

/-- The variance is nonnegative for `2 deg f ≤ ℓ`. -/
theorem var_nonneg {f : MvPolynomial ι ℝ} (hf : 2 * f.totalDegree ≤ ℓ) : 0 ≤ L.var f := by
  have h := L.sq_apply_mul_le hf (g := 1) (by simp)
  rw [mul_one, mul_one, map_one, mul_one] at h
  rw [var, sq f]
  linarith

/-- A pseudo-expectation `L'` given by reweighting `L` by `r` has `L r · Var_{L'} f` equal to the
weighted variance. -/
theorem weightedVar_eq_mul_var {ℓ' : ℕ} {L' : PseudoExpectation ι ℓ'} {r : MvPolynomial ι ℝ}
    (hr : 0 < L r) (hL' : ∀ g, L' g = L (r * g) / L r) (f : MvPolynomial ι ℝ) :
    L.weightedVar r f = L r * L'.var f := by
  simp only [weightedVar, var, hL']
  field_simp

/-- `L ((∑ᵢ cᵢ xᵢ)²) = ∑ᵢ ∑ⱼ cᵢ L (xᵢ xⱼ) cⱼ`. -/
theorem apply_sum_C_mul_X_sq (S : Finset ι) (c : ι → ℝ) :
    L ((∑ i ∈ S, C (c i) * X i) ^ 2) = ∑ i ∈ S, ∑ j ∈ S, c i * L (X i * X j) * c j := by
  rw [sq, sum_mul_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show C (c i) * X i * (C (c j) * X j) = C (c i * c j) * (X i * X j) by rw [map_mul]; ring,
    map_C_mul]
  ring

/-- `L (∑ᵢ cᵢ xᵢ) = ∑ᵢ cᵢ μᵢ`. -/
theorem apply_sum_C_mul_X (S : Finset ι) (c : ι → ℝ) :
    L (∑ i ∈ S, C (c i) * X i) = ∑ i ∈ S, c i * L.mean i := by
  simp [map_sum, mean]

private theorem totalDegree_sum_C_mul_X_le (S : Finset ι) (c : ι → ℝ) :
    (∑ i ∈ S, C (c i) * X i : MvPolynomial ι ℝ).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X i).le

/-- `M ≥ 0` for `ℓ ≥ 2`. -/
theorem posSemidef_secondMoment (hℓ : 2 ≤ ℓ) : L.secondMoment.PosSemidef := by
  refine ⟨IsHermitian.ext fun a b ↦ ?_, fun x ↦ ?_⟩
  · simp [secondMoment, mul_comm]
  · have h := L.map_mul_self_nonneg (f := ∑ i ∈ x.support, C (x i) * X i)
      (by have := totalDegree_sum_C_mul_X_le x.support x; omega)
    rw [← sq, apply_sum_C_mul_X_sq] at h
    simpa [Finsupp.sum, secondMoment] using h

/-- `Σ ≥ 0` for `ℓ ≥ 2`.

Known; for the covariance, the covariance of a pseudo-expectation of degree at least `2` is positive
semidefinite [BKS15, proof of Lemma 3.1], and over `{0, 1}ⁿ` [BS16, Lecture 1.2, proof of Lemma 23,
(28)]. -/
theorem posSemidef_cov (hℓ : 2 ≤ ℓ) : L.cov.PosSemidef := by
  refine ⟨IsHermitian.ext fun a b ↦ ?_, fun x ↦ ?_⟩
  · simp [cov, secondMoment, Matrix.vecMulVec_apply, mul_comm]
  · have h := L.var_nonneg (f := ∑ i ∈ x.support, C (x i) * X i)
      (by have := totalDegree_sum_C_mul_X_le x.support x; omega)
    rw [var, apply_sum_C_mul_X_sq, apply_sum_C_mul_X, sq, sum_mul_sum, ← sum_sub_distrib] at h
    convert h using 1
    simp only [Finsupp.sum, star_trivial]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [cov, secondMoment, Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
    ring

end PseudoExpectation

end SoS
