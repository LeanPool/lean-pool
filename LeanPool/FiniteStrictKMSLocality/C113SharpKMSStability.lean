/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SharpCoherentDefect
public import LeanPool.FiniteStrictKMSLocality.C113KMSDefectCentering

/-! DRE11 Theorem A for the literal KMS reversal, actual fixed noise and
canonical Sylvester completion. No stability estimate is a premise. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.CoherentStability
open C113.SchattenOne
variable {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k]

omit [Nonempty n] in
lemma canonical_reversed_drift {M B0 : Matrix n n ℂ}
    (hM : M.PosDef) (hB0 : B0.IsHermitian) (L : k → Matrix n n ℂ)
    (hSyl : B0 * M + M * B0 =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L)) :
    M * (C113.drift B0 (C113.jumpIntensity L))ᴴ * M⁻¹ =
      C113.drift B0 (C113.jumpIntensity L) := by
  let _ := hM.isUnit.invertible
  rw [← C113.drift_modular hB0 (C113.jumpIntensity_hermitian L) hSyl]
  exact Matrix.mul_inv_cancel_right_of_invertible (A := M) (C113.drift B0 (C113.jumpIntensity L))

omit [Nonempty n] in
lemma drift_residual_left {M B B0 : Matrix n n ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (hB0 : B0.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hSyl : B0 * M + M * B0 =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L)) :
    C113.drift B (C113.jumpIntensity L) -
        M * (C113.drift B (C113.jumpIntensity L))ᴴ * M⁻¹ =
      -Complex.I • defectMatrix M (B - B0) := by
  have hd : C113.drift B (C113.jumpIntensity L) =
      C113.drift B0 (C113.jumpIntensity L) - Complex.I • (B - B0) := by
    dsimp [C113.drift]
    module
  have hs : (C113.drift B (C113.jumpIntensity L))ᴴ =
      (C113.drift B0 (C113.jumpIntensity L))ᴴ + Complex.I • (B - B0) := by
    rw [hd]
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, hB.eq, hB0.eq]
  rw [hs, hd, Matrix.mul_add, Matrix.add_mul, canonical_reversed_drift hM hB0 L hSyl]
  simp only [defectMatrix, smul_mul_assoc, mul_smul_comm]
  module

omit [Nonempty n] in
lemma drift_residual_right {M B B0 : Matrix n n ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (hB0 : B0.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hSyl : B0 * M + M * B0 =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L)) :
    (C113.drift B (C113.jumpIntensity L))ᴴ -
        M⁻¹ * C113.drift B (C113.jumpIntensity L) * M =
      Complex.I • (defectMatrix M (B - B0))ᴴ := by
  have hh := congrArg Matrix.conjTranspose (drift_residual_left hM hB hB0 L hSyl)
  simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hM.isHermitian.eq,
    hM.isHermitian.inv.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    Matrix.mul_assoc] using hh

omit [Nonempty n] in
/-- The source drift identity Delta_C=(G-G#)-(Phi-Phi#), proved for the
actual generator, true accepted adjoint and literal Γ_M reversal. -/
theorem coherent_defect_split {M B B0 : Matrix n n ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (hB0 : B0.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hSyl : B0 * M + M * B0 =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L)) :
    defectMap M (B - B0) =
      (generatorMap B L - generatorSharpMap M B L) -
      ((C113.noiseOperator L).toLinearMap - noiseSharpMap M L) := by
  rw [generator_defect_drift hM hB, drift_residual_left hM hB hB0 L hSyl,
    drift_residual_right hM hB hB0 L hSyl, noiseSharpMap_eq_reversed hM.isHermitian]
  apply LinearMap.ext
  intro X
  let A := defectMatrix M (B - B0)
  let P := (C113.noiseOperator L) X - (C113.noiseOperator (reversedKraus M L)) X
  change -Complex.I • (A * X - X * Aᴴ) =
    (P + (-Complex.I • A) * X + X * (Complex.I • Aᴴ)) - P
  simp only [smul_mul_assoc, mul_smul_comm]
  module

omit [Nonempty n] in
lemma generatorSharp_diamondValues_bddAbove {M B : Matrix n n ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (L : k → Matrix n n ℂ) :
    BddAbove (diamondValues (generatorSharpMap M B L)) := by
  rw [generatorSharpMap_drift hM hB, noiseSharpMap_eq_reversed hM.isHermitian]
  apply diamondValues_add_bddAbove
  · apply diamondValues_add_bddAbove
    · exact Centering.noise_bddAbove _
    · exact Centering.leftMul_bddAbove _
  · exact Centering.rightMul_bddAbove _

omit [Nonempty n] in
lemma noiseSharp_diamondValues_bddAbove {M : Matrix n n ℂ}
    (hM : M.PosDef) (L : k → Matrix n n ℂ) :
    BddAbove (diamondValues (noiseSharpMap M L)) := by
  rw [noiseSharpMap_eq_reversed hM.isHermitian]
  exact Centering.noise_bddAbove _

/-- Original fixed-noise sharp forward residual bound for arbitrary
positive M and a genuine canonical Hermitian Sylvester completion B0.
The right side uses the actual full generator and CP-map defects. -/
theorem fixed_noise_sharp_stability {M B B0 : Matrix n n ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (hB0 : B0.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hSyl : B0 * M + M * B0 =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L)) :
    diamondNorm (generatorMap B L - generatorMap B0 L) ≤
      (diamondNorm (generatorMap B L - generatorSharpMap M B L) +
        diamondNorm ((C113.noiseOperator L).toLinearMap - noiseSharpMap M L)) / 2 := by
  rw [fixed_noise_difference]
  have hh := coherent_le_half_defect hM (hB.sub hB0)
  rw [coherent_defect_split hM hB hB0 L hSyl] at hh
  have hg := diamondValues_sub_bddAbove _ _ (generator_diamondValues_bddAbove B L)
    (generatorSharp_diamondValues_bddAbove hM hB L)
  have hp := diamondValues_sub_bddAbove _ _ (Centering.noise_bddAbove L)
    (noiseSharp_diamondValues_bddAbove hM L)
  have ht := diamondNorm_sub_le _ _ hg hp
  linarith

/-- Critic2 centering removes the separate eta term with the original
traceless Kraus gauge, giving the source 5/2 generator-defect coefficient. -/
theorem centered_fixed_noise_stability {M B B0 : Matrix n n ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (hB0 : B0.IsHermitian)
    (L : k → Matrix n n ℂ) (hL : ∀ a, Matrix.trace (L a) = 0)
    (hSyl : B0 * M + M * B0 =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L)) :
    diamondNorm (generatorMap B L - generatorMap B0 L) ≤
      (5 / 2 : ℝ) * diamondNorm (generatorMap B L - generatorSharpMap M B L) := by
  have hh := fixed_noise_sharp_stability hM hB hB0 L hSyl
  have he := kms_noise_defect_diamond_le_four hM hB L hL
  linarith


end C113.CoherentStability
