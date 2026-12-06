/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetEvolution
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Actual finite Kraus realization of the source Gibbs reset. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Kronecker
namespace C113
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Literal reset jumps in a diagonal density basis. -/
def resetJump (p : n → ℝ) (ij : n × n) : Matrix n n ℂ :=
  Matrix.single ij.1 ij.2 (Real.sqrt (p ij.1) : ℂ)

lemma resetJump_conjugate (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : Matrix n n ℂ) (i j : n) :
    resetJump p (i,j) * X * (resetJump p (i,j))ᴴ =
      Matrix.single i i ((p i : ℂ) * X j j) := by
  simp only [resetJump, Matrix.conjTranspose_single, Complex.star_def,
    Complex.conj_ofReal, Matrix.single_mul_mul_single]
  congr 1
  calc
    _ = ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ)) * X j j := by ring
    _ = _ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

theorem resetJump_noise (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) (X : Matrix n n ℂ) :
    noiseMap (resetJump p) X = Matrix.trace X • Matrix.diagonal (fun i => (p i : ℂ)) := by
  simp only [noiseMap, Fintype.sum_prod_type, resetJump_conjugate p hp]
  ext a b
  by_cases hab : a = b
  · subst b
    suffices (∑ j, (p a : ℂ) * X j j) = Matrix.trace X * (p a : ℂ) by
      simpa [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul] using this
    rw [← Finset.mul_sum, mul_comm]
    rfl
  · simp [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, hab, ite_and,
      eq_comm]

theorem resetJump_intensity (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : jumpIntensity (resetJump p) = 1 := by
  have he (i j : n) : (resetJump p (i,j))ᴴ * resetJump p (i,j) =
      Matrix.single j j (p i : ℂ) := by
    simp only [resetJump, Matrix.conjTranspose_single, Complex.star_def,
      Complex.conj_ofReal, Matrix.single_mul_single_same,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  simp only [jumpIntensity, Fintype.sum_prod_type, he]
  ext a b
  by_cases hab : a = b
  · subst b
    simpa [Matrix.sum_apply, Matrix.single_apply, ite_and, ← Complex.ofReal_sum] using
      congrArg Complex.ofReal hs
  · simp [Matrix.sum_apply, Matrix.single_apply, hab, ite_and, eq_comm]

/-- The actual unit-rate reset is a genuine GKSL expression. -/
theorem resetJump_generator (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : Matrix n n ℂ) :
    generator 0 (resetJump p) X =
      Matrix.trace X • Matrix.diagonal (fun i => (p i : ℂ)) - X := by
  rw [generator, resetJump_noise p hp, resetJump_intensity p hp hs]
  simp only [zero_mul, mul_zero, sub_self, smul_zero, zero_add, Matrix.one_mul,
    Matrix.mul_one]
  congr 1
  module

/-- Actual normalized Gibbs weights, used to instantiate the reset jumps. -/
def resetGibbsWeights (β : ℝ) (E : n → ℝ) (i : n) : ℝ :=
  Real.exp (-β * E i) / partitionFunction β E

omit [DecidableEq n] in
lemma resetGibbsWeights_nonneg [Nonempty n] (β : ℝ) (E : n → ℝ) (i : n) :
    0 ≤ resetGibbsWeights β E i := (div_pos (Real.exp_pos _) (partitionFunction_pos β E)).le

omit [DecidableEq n] in
lemma resetGibbsWeights_sum [Nonempty n] (β : ℝ) (E : n → ℝ) :
    ∑ i, resetGibbsWeights β E i = 1 := by
  simp only [resetGibbsWeights, ← Finset.sum_div]
  exact div_self (partitionFunction_pos β E).ne'

/-- The Gibbs reset generator on every actual matrix, without a desired GKSL premise. -/
theorem gibbs_reset_actual_gksl [Nonempty n] (β : ℝ) (E : n → ℝ) (X : Matrix n n ℂ) :
    generator 0 (resetJump (resetGibbsWeights β E)) X =
      resetProjection (diagonalGibbs β E) X - X := by
  rw [resetJump_generator _ (resetGibbsWeights_nonneg β E) (resetGibbsWeights_sum β E)]
  rw [resetProjection_apply, diagonalGibbs_eq_diagonal]
  rfl

/-- Literal matrix amplification: apply the map to each pair of ancilla indices.
System indices are first; all finite ancilla dimensions will be quantified. -/
def matrixAmplification {m : Type*} (Φ : Matrix n n ℂ → Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun a b => Φ (fun i j => X (i,a.2) (j,b.2)) a.1 b.1

omit [DecidableEq n] in
lemma matrixAmplification_conjugation {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (fun Y => A * Y * Aᴴ) X =
      (A ⊗ₖ (1 : Matrix m m ℂ)) * X * (A ⊗ₖ (1 : Matrix m m ℂ))ᴴ := by
  ext ⟨a,u⟩ ⟨b,v⟩
  let Y : Matrix n n ℂ := Matrix.of (fun i j ↦ X (i, u) (j, v))
  change (A * Y * Aᴴ) a b = _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, Finset.sum_mul, apply_ite, Y]

omit [DecidableEq n] in
lemma matrixAmplification_noiseMap {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (L : k → Matrix n n ℂ) (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (noiseMap L) X =
      ∑ j, (L j ⊗ₖ (1 : Matrix m m ℂ)) * X * (L j ⊗ₖ (1 : Matrix m m ℂ))ᴴ := by
  ext a b
  let Y : Matrix n n ℂ := Matrix.of (fun i q => X (i,a.2) (q,b.2))
  change (noiseMap L Y) a.1 b.1 = _
  simp only [noiseMap, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun Y => Y a b) (matrixAmplification_conjugation (L j) X)

omit [DecidableEq n] in
/-- Actual complete positivity: every finite matrix amplification of the true
Kraus map preserves positive semidefinite matrices, including empty dimensions. -/
theorem noiseMap_amplification_posSemidef {k m : Type*}
    [Fintype k] [Finite m]
    (L : k → Matrix n n ℂ) {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (noiseMap L) X).PosSemidef := by
  classical
  let := Fintype.ofFinite m
  rw [matrixAmplification_noiseMap]
  apply Matrix.posSemidef_sum
  intro j hj
  exact hX.mul_mul_conjTranspose_same _

/-- The actual Gibbs reset projection is completely positive at every finite
ancilla dimension, by the derived genuine Kraus identity. -/
theorem gibbs_reset_amplification_posSemidef [Nonempty n] {m : Type*}
    [Finite m] (β : ℝ) (E : n → ℝ)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (resetProjection (diagonalGibbs β E)) X).PosSemidef := by
  have he : noiseMap (resetJump (resetGibbsWeights β E)) =
      (resetProjection (diagonalGibbs β E) : Matrix n n ℂ → Matrix n n ℂ) := by
    funext Y
    rw [resetJump_noise _ (resetGibbsWeights_nonneg β E), resetProjection_apply,
      diagonalGibbs_eq_diagonal]
    rfl
  rw [← he]
  exact noiseMap_amplification_posSemidef _ hX

omit [DecidableEq n] in
/-- Every finite amplification of the true reset projection preserves the
actual matrix trace once rho has trace one. -/
theorem resetProjection_amplification_trace {m : Type*} [Fintype m]
    (ρ : Matrix n n ℂ) (hρ : Matrix.trace ρ = 1)
    (X : Matrix (n × m) (n × m) ℂ) :
    Matrix.trace (matrixAmplification (resetProjection ρ) X) = Matrix.trace X := by
  change (∑ a : n × m, (∑ j : n, X (j,a.2) (j,a.2)) * ρ a.1 a.1) =
    ∑ a : n × m, X a a
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hr : ∑ i, ρ i i = 1 := hρ
  simp_rw [← Finset.mul_sum, hr, mul_one]
  exact Finset.sum_comm

/-- The exact Gibbs reset is CPTP at every finite ancilla dimension: both
positive semidefiniteness and true trace preservation are derived. -/
theorem gibbs_reset_amplification_cptp [Nonempty n] {m : Type*}
    [Fintype m] (β : ℝ) (E : n → ℝ)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (resetProjection (diagonalGibbs β E)) X).PosSemidef ∧
      Matrix.trace (matrixAmplification (resetProjection (diagonalGibbs β E)) X) =
        Matrix.trace X := by
  exact ⟨gibbs_reset_amplification_posSemidef β E hX,
    resetProjection_amplification_trace _ (diagonalGibbs_trace β E) X⟩

end C113
