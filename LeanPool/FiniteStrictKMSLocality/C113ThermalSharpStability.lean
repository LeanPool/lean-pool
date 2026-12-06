/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SharpKMSStability

/-! The original sharp and centered stability statements with actual Gibbs
weight and canonical thermal completion, for arbitrary finite Hermitian H. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.CoherentStability
open C113.SchattenOne
variable {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k]

omit [Nonempty n] in
/-- The literal finite Hermitian Gibbs exponential is positive definite,
with no spectral or Gibbs-positivity bridge assumed. -/
lemma thermal_weight_posDef {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp ((-β / 2 : ℂ) • H)).PosDef := by
  rw [C113.ThermalSpectral.modular_exponential_transport hH β]
  unfold C113.ThermalSpectral.conjugate
  apply (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hH.eigenvectorUnitary))).mpr
  exact C113.modularDiagonal_posDef _ (fun i => Real.exp_pos _)

/-- DRE11 Theorem A with the accepted actual finite Hermitian thermal
completion and actual positive Gibbs weight, in arbitrary eigenbasis. -/
theorem thermal_fixed_noise_sharp_stability {H B : Matrix n n ℂ}
    (hH : H.IsHermitian) (β : ℝ) (hB : B.IsHermitian) (L : k → Matrix n n ℂ) :
    let M := NormedSpace.exp ((-β / 2 : ℂ) • H)
    diamondNorm (generatorMap B L - generatorMap (canonicalCompletion hH β L) L) ≤
      (diamondNorm (generatorMap B L - generatorSharpMap M B L) +
        diamondNorm ((C113.noiseOperator L).toLinearMap - noiseSharpMap M L)) / 2 := by
  dsimp only
  exact fixed_noise_sharp_stability (thermal_weight_posDef hH β) hB
    (canonicalCompletion_hermitian hH β L) L (canonicalCompletion_sylvester hH β L)

/-- DRE13's necessary centered-gauge coherent contribution 5delta/2,
for the literal generator and Gibbs reversal, with no eta assumption. -/
theorem thermal_centered_fixed_noise_stability {H B : Matrix n n ℂ}
    (hH : H.IsHermitian) (β : ℝ) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (hL : ∀ a, Matrix.trace (L a) = 0) :
    let M := NormedSpace.exp ((-β / 2 : ℂ) • H)
    diamondNorm (generatorMap B L - generatorMap (canonicalCompletion hH β L) L) ≤
      (5 / 2 : ℝ) * diamondNorm (generatorMap B L - generatorSharpMap M B L) := by
  dsimp only
  exact centered_fixed_noise_stability (thermal_weight_posDef hH β) hB
    (canonicalCompletion_hermitian hH β L) L hL (canonicalCompletion_sylvester hH β L)


end C113.CoherentStability
