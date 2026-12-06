/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetCentered

/-! Actual centered reset map's modular closure, not individual-jump closure. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace C113
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma resetJump_adjoint_noise (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : Matrix n n ℂ) :
    noiseAdjoint (resetJump p) X = (∑ i, (p i : ℂ) * X i i) • (1 : Matrix n n ℂ) := by
  have he (i j : n) : (resetJump p (i,j))ᴴ * X * resetJump p (i,j) =
      Matrix.single j j ((p i : ℂ) * X i i) := by
    simp only [resetJump, Matrix.conjTranspose_single, Complex.star_def,
      Complex.conj_ofReal, Matrix.single_mul_mul_single]
    congr 1
    calc
      _ = ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ)) * X i i := by ring
      _ = _ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  simp only [noiseAdjoint, Fintype.sum_prod_type, he]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, hab, ite_and,
      eq_comm]

lemma centered_jump_adjoint_noise (L X : Matrix n n ℂ) (a : ℝ) :
    (L - (a : ℂ) • 1)ᴴ * X * (L - (a : ℂ) • 1) =
      Lᴴ * X * L - (a : ℂ) • (Lᴴ * X) - (a : ℂ) • (X * L) +
        ((a : ℂ)^2) • X := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, smul_mul_assoc, mul_smul_comm]
  module

theorem centeredResetJump_noiseAdjoint (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : Matrix n n ℂ) :
    noiseAdjoint (centeredResetJump p) X =
      (∑ i, (p i : ℂ) * X i i) • (1 : Matrix n n ℂ) -
        (1 / (Fintype.card n : ℂ)) •
          (Matrix.diagonal (fun i => (p i : ℂ)) * X + X * Matrix.diagonal (fun i => (p i : ℂ))) +
        (1 / (Fintype.card n : ℂ)^2) • X := by
  have hleft : (∑ ij, (resetCenterScalar p ij : ℂ) • ((resetJump p ij)ᴴ * X)) =
      (1 / (Fintype.card n : ℂ)) • (Matrix.diagonal (fun i => (p i : ℂ)) * X) := by
    simp_rw [← smul_mul_assoc, resetCenterScalar_adjoint]
    rw [← Finset.sum_mul, resetCenterScalar_weighted_sum p hp, smul_mul_assoc]
  have hright : (∑ ij, (resetCenterScalar p ij : ℂ) • (X * resetJump p ij)) =
      (1 / (Fintype.card n : ℂ)) • (X * Matrix.diagonal (fun i => (p i : ℂ))) := by
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, resetCenterScalar_weighted_sum p hp, mul_smul_comm]
  simp only [noiseAdjoint, centeredResetJump, centered_jump_adjoint_noise]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hleft, hright, ← Finset.sum_smul, resetCenterScalar_complex_sq_sum p hp hs]
  change noiseAdjoint (resetJump p) X - _ - _ + _ = _
  rw [resetJump_adjoint_noise p hp]
  module

lemma reset_trace_gamma (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) (X : Matrix n n ℂ) :
    Matrix.trace (gamma (modularDiagonal (fun i => Real.sqrt (p i))) X) =
      ∑ i, (p i : ℂ) * X i i := by
  simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ)) * X i i := by ring
    _ = _ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

/-- Source's actual centered reset CP map is modularly closed for M=sqrt(rho).
The paired Kraus sum is essential; individual off-diagonal jumps need not be closed. -/
theorem centeredResetJump_noise_kms (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : Matrix n n ℂ) :
    noiseMap (centeredResetJump p) (gamma (modularDiagonal (fun i => Real.sqrt (p i))) X) =
      gamma (modularDiagonal (fun i => Real.sqrt (p i)))
        (noiseAdjoint (centeredResetJump p) X) := by
  rw [centeredResetJump_noise p hp hs, reset_trace_gamma p hp,
    centeredResetJump_noiseAdjoint p hp hs]
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    have hsqrt : (Real.sqrt (p a) : ℂ)^2 = (p a : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hp a)]
    linear_combination -(∑ i, (p i : ℂ) * X i i) * hsqrt
  · simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, mul_zero]
    ring


/-- Actual displayed adjoint of the literal centered reset generator. -/
theorem centeredResetJump_generatorAdjoint (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : Matrix n n ℂ) :
    generatorAdjoint 0 (centeredResetJump p) X =
      (∑ i, (p i : ℂ) * X i i) • (1 : Matrix n n ℂ) - X := by
  rw [generatorAdjoint, centeredResetJump_noiseAdjoint p hp hs,
    centeredResetJump_intensity p hp hs]
  simp only [zero_mul, mul_zero, sub_self, smul_zero, zero_add, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  module

/-- Modular closure for any real diagonal mass whose square is proportional
 to the actual density weights. This retains the source's unnormalized Gibbs M. -/
theorem centeredResetJump_noise_kms_proportional (p m : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (c : ℝ)
    (hpm : ∀ i, p i = c * (m i) ^ 2) (X : Matrix n n ℂ) :
    noiseMap (centeredResetJump p) (gamma (modularDiagonal m) X) =
      gamma (modularDiagonal m) (noiseAdjoint (centeredResetJump p) X) := by
  rw [centeredResetJump_noise p hp hs, centeredResetJump_noiseAdjoint p hp hs]
  have hwt : (∑ i, (p i : ℂ) * X i i) =
      (c : ℂ) * Matrix.trace (gamma (modularDiagonal m) X) := by
    simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpm i]
    push_cast
    ring
  rw [hwt]
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    rw [hpm a]
    push_cast
    ring
  · simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, mul_zero]
    ring

/-- Actual centered reset full-generator KMS identity for the same proportional mass. -/
theorem centeredResetJump_generator_kms_proportional (p m : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (c : ℝ)
    (hpm : ∀ i, p i = c * (m i) ^ 2) (X : Matrix n n ℂ) :
    generator 0 (centeredResetJump p) (gamma (modularDiagonal m) X) =
      gamma (modularDiagonal m) (generatorAdjoint 0 (centeredResetJump p) X) := by
  rw [centeredResetJump_generator p hp hs, centeredResetJump_generatorAdjoint p hp hs]
  have hwt : (∑ i, (p i : ℂ) * X i i) =
      (c : ℂ) * Matrix.trace (gamma (modularDiagonal m) X) := by
    simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpm i]
    push_cast
    ring
  rw [hwt]
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    rw [hpm a]
    push_cast
    ring
  · simp only [gamma, modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, mul_zero]
    ring

omit [DecidableEq n] in
lemma resetGibbsWeights_mass_proportional (β : ℝ) (E : n → ℝ) (i : n) :
    resetGibbsWeights β E i = (partitionFunction β E)⁻¹ * (gibbsMass β E i)^2 := by
  have he : (gibbsMass β E i)^2 = Real.exp (-β * E i) := by
    rw [gibbsMass, pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, resetGibbsWeights]
  ring

/-- Original Gibbs metric M=exp(-beta H/2): true paired centered-map and
full-generator KMS closure, not an individual Kraus-jump promise. -/
theorem gibbs_centered_reset_kms [Nonempty n] (β : ℝ) (E : n → ℝ)
    (X : Matrix n n ℂ) :
    noiseMap (centeredResetJump (resetGibbsWeights β E))
        (gamma (modularDiagonal (gibbsMass β E)) X) =
      gamma (modularDiagonal (gibbsMass β E))
        (noiseAdjoint (centeredResetJump (resetGibbsWeights β E)) X) ∧
    generator 0 (centeredResetJump (resetGibbsWeights β E))
        (gamma (modularDiagonal (gibbsMass β E)) X) =
      gamma (modularDiagonal (gibbsMass β E))
        (generatorAdjoint 0 (centeredResetJump (resetGibbsWeights β E)) X) :=
  ⟨centeredResetJump_noise_kms_proportional _ _ (resetGibbsWeights_nonneg β E)
      (resetGibbsWeights_sum β E) _ (resetGibbsWeights_mass_proportional β E) X,
    centeredResetJump_generator_kms_proportional _ _ (resetGibbsWeights_nonneg β E)
      (resetGibbsWeights_sum β E) _ (resetGibbsWeights_mass_proportional β E) X⟩

end C113
