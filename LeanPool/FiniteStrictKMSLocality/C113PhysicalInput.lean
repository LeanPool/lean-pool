/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113QubitTarget

/-! C113 Physical Input for the selected C113 scope. -/

@[expose] public section


open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace C113Physical

/-- The matrix embedding the domain-wall configurations into the spin basis. -/
def wallEmbedding (N : ℕ) : Matrix (Basis N) (Fin (N + 1)) ℂ :=
  fun x p => if x = wall N p then 1 else 0

/-- The Hilbert matrix indexed by the selected domain-wall positions. -/
def finiteHilbert (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  C113Hilbert.hilbert (fun p => (p.val : ℤ))
/-- The finite Hilbert matrix embedded in the physical spin basis. -/
def amplificationInput (N : ℕ) : Op N :=
  wallEmbedding N * finiteHilbert N * (wallEmbedding N)ᴴ
/-- The identity plus one quarter of the embedded amplification input. -/
def intensity (N : ℕ) : Op N := 1 + (1 / 4 : ℝ) • amplificationInput N

lemma wallEmbedding_wall (N : ℕ) (p q : Fin (N + 1)) :
    wallEmbedding N (wall N p) q = if p = q then 1 else 0 := by
  simp [wallEmbedding, (wall_injective N).eq_iff]

lemma wallEmbedding_isometry (N : ℕ) :
    (wallEmbedding N)ᴴ * wallEmbedding N = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wallEmbedding,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (wall N p)]
  · simp [Matrix.one_apply, (wall_injective N).eq_iff]
  · intro x hx hxp
    simp [hxp]
  · simp

lemma wallEmbedding_norm (N : ℕ) : ‖wallEmbedding N‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (wallEmbedding N)
  rw [wallEmbedding_isometry, norm_one] at h
  nlinarith [norm_nonneg (wallEmbedding N)]

lemma amplificationInput_hermitian (N : ℕ) : (amplificationInput N).IsHermitian := by
  have hh := C113Hilbert.hilbert_hermitian (fun p : Fin (N + 1) => (p.val : ℤ))
  exact Matrix.isHermitian_mul_mul_conjTranspose (wallEmbedding N) hh

lemma amplificationInput_norm_le (N : ℕ) : ‖amplificationInput N‖ ≤ Real.pi := by
  calc
    _ ≤ (‖wallEmbedding N‖ * ‖finiteHilbert N‖) * ‖(wallEmbedding N)ᴴ‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖finiteHilbert N‖ := by rw [Matrix.l2_opNorm_conjTranspose, wallEmbedding_norm]; ring
    _ ≤ Real.pi := C113Hilbert.finite_hilbert_norm_le N

lemma amplificationInput_block (N : ℕ) (p q : Fin (N + 1)) :
    amplificationInput N (wall N p) (wall N q) = finiteHilbert N p q := by
  simp only [amplificationInput, Matrix.mul_apply, Matrix.conjTranspose_apply,
    wallEmbedding_wall, apply_ite star, star_one, star_zero]
  simp

lemma amplificationInput_zero_complement_row (N : ℕ) (x y : Basis N)
    (hx : ∀ p, x ≠ wall N p) : amplificationInput N x y = 0 := by
  simp [amplificationInput, Matrix.mul_apply, wallEmbedding, hx]

lemma amplificationInput_zero_complement_column (N : ℕ) (x y : Basis N)
    (hy : ∀ p, y ≠ wall N p) : amplificationInput N x y = 0 := by
  simp [amplificationInput, Matrix.mul_apply, Matrix.conjTranspose_apply, wallEmbedding, hy]

lemma amplificationInput_order_bounds (N : ℕ) :
    -(Real.pi • (1 : Op N)) ≤ amplificationInput N ∧
      amplificationInput N ≤ Real.pi • (1 : Op N) := by
  have hself : IsSelfAdjoint (amplificationInput N) := amplificationInput_hermitian N
  have hm := algebraMap_mono (Op N) (amplificationInput_norm_le N)
  constructor
  · have h := (neg_le_neg hm).trans
      (IsSelfAdjoint.neg_algebraMap_norm_le_self _ hself)
    simpa only [Algebra.algebraMap_eq_smul_one] using h
  · have h := (IsSelfAdjoint.le_algebraMap_norm_self _ hself).trans hm
    simpa only [Algebra.algebraMap_eq_smul_one] using h

lemma intensity_sandwich (N : ℕ) :
    (1 - Real.pi / 4) • (1 : Op N) ≤ intensity N ∧
      intensity N ≤ (1 + Real.pi / 4) • (1 : Op N) := by
  obtain ⟨hl, hu⟩ := amplificationInput_order_bounds N
  have hl' := add_le_add_left (smul_le_smul_of_nonneg_left hl (show (0 : ℝ) ≤ 1 / 4 by positivity))
    (1 : Op N)
  have hu' := add_le_add_left (smul_le_smul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 / 4 by positivity))
    (1 : Op N)
  constructor
  · convert hl' using 1 <;> simp only [intensity, smul_neg, smul_smul] <;> module
  · convert hu' using 1 <;> simp only [intensity, smul_smul] <;> module

lemma intensity_posDef (N : ℕ) : (intensity N).PosDef := by
  have hp : (0 : ℝ) < 1 - Real.pi / 4 := by linarith [Real.pi_lt_four]
  have hl : ((1 - Real.pi / 4) • (1 : Op N)).PosDef := Matrix.PosDef.one.smul hp
  exact Matrix.isStrictlyPositive_iff_posDef.mp
    (hl.isStrictlyPositive.of_le (intensity_sandwich N).1)

lemma intensity_norm_lt_two (N : ℕ) : ‖intensity N‖ < 2 := by
  calc
    _ ≤ ‖(1 : Op N)‖ + ‖(1 / 4 : ℝ) • amplificationInput N‖ := norm_add_le _ _
    _ = 1 + (1 / 4 : ℝ) * ‖amplificationInput N‖ := by
      rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
    _ ≤ 1 + (1 / 4 : ℝ) * Real.pi := by
      gcongr
      exact amplificationInput_norm_le N
    _ < 2 := by linarith [Real.pi_lt_four]

lemma amplificationInput_trace (N : ℕ) : Matrix.trace (amplificationInput N) = 0 := by
  rw [amplificationInput, Matrix.trace_mul_cycle,
    wallEmbedding_isometry, Matrix.one_mul]
  exact C113Hilbert.trace_hilbert _

lemma intensity_normalized_trace (N : ℕ) :
    Matrix.trace (intensity N) / (2 ^ N : ℂ) = 1 := by
  simp only [intensity, Matrix.trace_add, Matrix.trace_smul, amplificationInput_trace,
    smul_zero, add_zero, Matrix.trace_one, basis_card]
  have hn : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using div_self hn

end C113Physical
