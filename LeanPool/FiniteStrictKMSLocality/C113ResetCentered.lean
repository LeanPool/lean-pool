/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetKraus

/-! Literal trace-centered reset jumps and source Eq34. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace C113
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar removed from a reset jump to center its trace. -/
def resetCenterScalar (p : n → ℝ) (ij : n × n) : ℝ :=
  if ij.1 = ij.2 then Real.sqrt (p ij.1) / Fintype.card n else 0

/-- The reset jump after removing its scalar part. -/
def centeredResetJump (p : n → ℝ) (ij : n × n) : Matrix n n ℂ :=
  resetJump p ij - (resetCenterScalar p ij : ℂ) • 1

lemma resetJump_trace (p : n → ℝ) (i j : n) :
    Matrix.trace (resetJump p (i,j)) =
      if i = j then (Real.sqrt (p i) : ℂ) else 0 := by
  simp [resetJump, Matrix.trace, Matrix.diag_apply, Matrix.single_apply, ite_and, eq_comm]

lemma resetCenterScalar_eq_trace (p : n → ℝ) (ij : n × n) :
    (resetCenterScalar p ij : ℂ) = Matrix.trace (resetJump p ij) / (Fintype.card n : ℂ) := by
  rw [show ij = (ij.1,ij.2) from Prod.eta ij]
  rw [resetJump_trace]
  by_cases h : ij.1 = ij.2 <;> simp [resetCenterScalar, h]

theorem centeredResetJump_trace_zero [Nonempty n] (p : n → ℝ) (ij : n × n) :
    Matrix.trace (centeredResetJump p ij) = 0 := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [centeredResetJump, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, resetCenterScalar_eq_trace]
  simp [hn, smul_eq_mul]

lemma resetCenterScalar_sq_sum (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    (∑ ij, resetCenterScalar p ij ^ 2) = 1 / (Fintype.card n : ℝ)^2 := by
  simp only [Fintype.sum_prod_type]
  simp only [resetCenterScalar, ite_pow, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  simp_rw [div_pow, Real.sq_sqrt (hp _)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_div, hs]


lemma resetCenterScalar_adjoint (p : n → ℝ) (ij : n × n) :
    (resetCenterScalar p ij : ℂ) • (resetJump p ij)ᴴ =
      (resetCenterScalar p ij : ℂ) • resetJump p ij := by
  rcases ij with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [resetJump, Matrix.conjTranspose_single]
  · simp [resetCenterScalar, h]

lemma resetCenterScalar_weighted_sum (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ ij, (resetCenterScalar p ij : ℂ) • resetJump p ij) =
      (1 / (Fintype.card n : ℂ)) • Matrix.diagonal (fun i => (p i : ℂ)) := by
  ext a b
  by_cases hab : a = b
  · subst b
    suffices (Real.sqrt (p a) : ℂ) / (Fintype.card n : ℂ) * (Real.sqrt (p a) : ℂ) =
        1 / (Fintype.card n : ℂ) * (p a : ℂ) by
      simpa [Matrix.sum_apply, Fintype.sum_prod_type, resetCenterScalar, resetJump,
        Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, ite_and] using this
    rw [div_mul_eq_mul_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp a)]
    ring
  · simp [Matrix.sum_apply, Fintype.sum_prod_type, resetCenterScalar, resetJump,
      Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, hab, ite_and, eq_comm]

lemma centered_jump_product (L : Matrix n n ℂ) (a : ℝ) :
    (L - (a : ℂ) • 1)ᴴ * (L - (a : ℂ) • 1) =
      Lᴴ * L - (a : ℂ) • Lᴴ - (a : ℂ) • L + ((a : ℂ)^2) • 1 := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, smul_mul_assoc,
    mul_smul_comm]
  module

lemma centered_jump_noise (L X : Matrix n n ℂ) (a : ℝ) :
    (L - (a : ℂ) • 1) * X * (L - (a : ℂ) • 1)ᴴ =
      L * X * Lᴴ - (a : ℂ) • (L * X) - (a : ℂ) • (X * Lᴴ) +
        ((a : ℂ)^2) • X := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, smul_mul_assoc,
    mul_smul_comm]
  module


lemma resetCenterScalar_complex_sq_sum (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    (∑ ij, (resetCenterScalar p ij : ℂ)^2) = 1 / (Fintype.card n : ℂ)^2 := by
  have h := congrArg Complex.ofReal (resetCenterScalar_sq_sum p hp hs)
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast] using h

/-- Literal source Eq34 centered intensity, derived from the actual jumps. -/
theorem centeredResetJump_intensity (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    jumpIntensity (centeredResetJump p) =
      (1 + 1 / (Fintype.card n : ℂ)^2) • (1 : Matrix n n ℂ) -
        (2 / (Fintype.card n : ℂ)) • Matrix.diagonal (fun i => (p i : ℂ)) := by
  simp only [jumpIntensity, centeredResetJump, centered_jump_product]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp_rw [resetCenterScalar_adjoint]
  rw [resetCenterScalar_weighted_sum p hp, ← Finset.sum_smul,
    resetCenterScalar_complex_sq_sum p hp hs]
  change jumpIntensity (resetJump p) - _ - _ + _ = _
  rw [resetJump_intensity p hp hs]
  module

/-- Actual CP part after literal trace centering. -/
theorem centeredResetJump_noise (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : Matrix n n ℂ) :
    noiseMap (centeredResetJump p) X =
      Matrix.trace X • Matrix.diagonal (fun i => (p i : ℂ)) -
        (1 / (Fintype.card n : ℂ)) •
          (Matrix.diagonal (fun i => (p i : ℂ)) * X + X * Matrix.diagonal (fun i => (p i : ℂ))) +
        (1 / (Fintype.card n : ℂ)^2) • X := by
  have hleft : (∑ ij, (resetCenterScalar p ij : ℂ) • (resetJump p ij * X)) =
      (1 / (Fintype.card n : ℂ)) • (Matrix.diagonal (fun i => (p i : ℂ)) * X) := by
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul, resetCenterScalar_weighted_sum p hp, smul_mul_assoc]
  have hright : (∑ ij, (resetCenterScalar p ij : ℂ) • (X * (resetJump p ij)ᴴ)) =
      (1 / (Fintype.card n : ℂ)) • (X * Matrix.diagonal (fun i => (p i : ℂ))) := by
    simp_rw [← mul_smul_comm, resetCenterScalar_adjoint]
    rw [← Finset.mul_sum, resetCenterScalar_weighted_sum p hp, mul_smul_comm]
  simp only [noiseMap, centeredResetJump, centered_jump_noise]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hleft, hright, ← Finset.sum_smul, resetCenterScalar_complex_sq_sum p hp hs]
  change noiseMap (resetJump p) X - _ - _ + _ = _
  rw [resetJump_noise p hp]
  module

/-- Centering changes no coherent term and leaves the exact reset generator. -/
theorem centeredResetJump_generator (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : Matrix n n ℂ) :
    generator 0 (centeredResetJump p) X =
      Matrix.trace X • Matrix.diagonal (fun i => (p i : ℂ)) - X := by
  rw [generator, centeredResetJump_noise p hp hs, centeredResetJump_intensity p hp hs]
  simp only [zero_mul, mul_zero, sub_self, smul_zero, zero_add, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  module


omit [Fintype n] in
lemma thermalCompletion_diagonal (m p : n → ℝ) :
    thermalCompletion m (Matrix.diagonal (fun i => (p i : ℂ))) = 0 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [thermalCompletion]
  · simp [thermalCompletion, h]

/-- The source centered reset has exactly zero coherent completion. -/
theorem centeredResetJump_completion_zero (p m : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : thermalCompletion m (jumpIntensity (centeredResetJump p)) = 0 := by
  rw [centeredResetJump_intensity p hp hs, thermalCompletion_sub,
    thermalCompletion_smul, thermalCompletion_smul, thermalCompletion_one,
    thermalCompletion_diagonal]
  simp

/-- The source strength S_R is the actual normalized intensity trace. -/
theorem centeredResetJump_strength [Nonempty n] (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    Matrix.trace (jumpIntensity (centeredResetJump p)) / (Fintype.card n : ℂ) =
      1 - 1 / (Fintype.card n : ℂ)^2 := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : Matrix.trace (Matrix.diagonal (fun i => (p i : ℂ))) = 1 := by
    simpa [Matrix.trace_diagonal, ← Complex.ofReal_sum] using congrArg Complex.ofReal hs
  rw [centeredResetJump_intensity p hp hs, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, ht]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Both source Loewner bounds follow from normalized nonnegative weights. -/
theorem centeredResetJump_intensity_bounds (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    (jumpIntensity (centeredResetJump p) -
      (((1 - 1 / (Fintype.card n : ℝ))^2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
    (((1 + 1 / (Fintype.card n : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      jumpIntensity (centeredResetJump p)).PosSemidef := by
  have hpu (i : n) : p i ≤ 1 := by
    calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
         _ = 1 := hs
  rw [centeredResetJump_intensity p hp hs]
  constructor
  · convert Matrix.PosSemidef.diagonal
      (d := fun i => (((2 / (Fintype.card n : ℝ)) * (1 - p i) : ℝ) : ℂ))
      (fun i => ?_) using 1
    · ext i j
      by_cases h : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.diagonal_apply_eq, mul_one]
        push_cast
        simp only [div_eq_mul_inv]
        ring
      · simp [h]
    · change (0 : ℂ) ≤ (((2 / (Fintype.card n : ℝ)) * (1 - p i) : ℝ) : ℂ)
      exact_mod_cast (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (hpu i)))
  · convert Matrix.PosSemidef.diagonal
      (d := fun i => (((2 / (Fintype.card n : ℝ)) * p i : ℝ) : ℂ))
      (fun i => ?_) using 1
    · ext i j
      by_cases h : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.diagonal_apply_eq, mul_one]
        push_cast
        simp only [div_eq_mul_inv]
        ring
      · simp [h]
    · change (0 : ℂ) ≤ (((2 / (Fintype.card n : ℝ)) * p i : ℝ) : ℂ)
      exact_mod_cast (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)) (hp i))

/-- The actual Gibbs centered gauge generates exactly the reset with B=0. -/
theorem gibbs_centered_reset_actual_gksl [Nonempty n] (β : ℝ) (E : n → ℝ)
    (X : Matrix n n ℂ) :
    generator 0 (centeredResetJump (resetGibbsWeights β E)) X =
      resetProjection (diagonalGibbs β E) X - X := by
  rw [centeredResetJump_generator _ (resetGibbsWeights_nonneg β E) (resetGibbsWeights_sum β E)]
  rw [resetProjection_apply, diagonalGibbs_eq_diagonal]
  rfl

/-- Literal centered reset CP part remains completely positive at every finite amplification. -/
theorem centeredResetJump_amplification_posSemidef {m : Type*}
    [Finite m] (p : n → ℝ)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (noiseMap (centeredResetJump p)) X).PosSemidef :=
  noiseMap_amplification_posSemidef _ hX

end C113
