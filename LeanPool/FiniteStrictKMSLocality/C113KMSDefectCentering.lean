/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CenteredDefect

/-! Literal Γ_M-adjoint-Γ_M^{-1} reversal and Critic2 η ≤ 4δ.
The adjoint below is the accepted trace-Hilbert-Schmidt adjoint when B is
Hermitian; its trace duality is proved in C113KMSCompletion. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.SchattenOne
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
local notation "Map" => Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ

/-- The modular sandwich map given by left and right multiplication by `M`. -/
def gammaMap (M : Matrix n n ℂ) : Map := Centering.sandwichMap M M

/-- Kraus adjoints conjugated by the modular weight. -/
def reversedKraus (M : Matrix n n ℂ) (L : k → Matrix n n ℂ) : k → Matrix n n ℂ :=
  fun a => M * (L a)ᴴ * M⁻¹

/-- The noise map built from the adjoints of the jumps. -/
def adjointNoiseMap (L : k → Matrix n n ℂ) : Map :=
  (C113.noiseOperator (fun a => (L a)ᴴ)).toLinearMap

/-- The trace-adjoint GKSL generator as a linear map. -/
def generatorAdjointMap (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) : Map :=
  Complex.I • (leftMulMap B - rightMulMap B) + adjointNoiseMap L -
    (1 / 2 : ℂ) • (leftMulMap (C113.jumpIntensity L) + rightMulMap (C113.jumpIntensity L))

/-- The modular transform of the adjoint noise map. -/
def noiseSharpMap (M : Matrix n n ℂ) (L : k → Matrix n n ℂ) : Map :=
  (gammaMap M).comp ((adjointNoiseMap L).comp (gammaMap M⁻¹))

/-- The modular transform of the adjoint GKSL generator. -/
def generatorSharpMap (M B : Matrix n n ℂ) (L : k → Matrix n n ℂ) : Map :=
  (gammaMap M).comp ((generatorAdjointMap B L).comp (gammaMap M⁻¹))

@[simp] lemma gammaMap_apply (M X : Matrix n n ℂ) : gammaMap M X = C113.gamma M X := rfl

@[simp] lemma adjointNoiseMap_apply (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    adjointNoiseMap L X = C113.noiseAdjoint L X := by
  simp [adjointNoiseMap, C113.noiseAdjoint, C113.noiseMap]

@[simp] lemma generatorAdjointMap_apply (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : generatorAdjointMap B L X = C113.generatorAdjoint B L X := by
  dsimp [generatorAdjointMap, leftMulMap, rightMulMap, C113.generatorAdjoint]
  rw [adjointNoiseMap_apply]

@[simp] lemma generatorSharpMap_apply (M B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : generatorSharpMap M B L X =
      C113.gamma M (C113.generatorAdjoint B L (C113.gamma M⁻¹ X)) := by
  simp only [generatorSharpMap, LinearMap.comp_apply, gammaMap_apply, generatorAdjointMap_apply]

lemma generatorAdjointMap_hilbertSchmidt {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    Matrix.trace (Yᴴ * generatorMap B L X) = Matrix.trace ((generatorAdjointMap B L Y)ᴴ * X) := by
  simpa only [generatorMap_apply, generatorAdjointMap_apply] using
    C113.generator_hilbertSchmidt hB L X Y

lemma noiseSharpMap_eq_reversed {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (L : k → Matrix n n ℂ) :
    noiseSharpMap M L = (C113.noiseOperator (reversedKraus M L)).toLinearMap := by
  apply LinearMap.ext; intro X
  simp only [noiseSharpMap, LinearMap.comp_apply, gammaMap_apply, adjointNoiseMap_apply,
    C113.gamma, C113.noiseAdjoint, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  simp only [reversedKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hM.eq, hM.inv.eq, Matrix.mul_assoc]

omit [Fintype k] in
lemma reversedKraus_trace {M : Matrix n n ℂ} (hM : M.PosDef)
    (L : k → Matrix n n ℂ) (a : k) :
    Matrix.trace (reversedKraus M L a) = star (Matrix.trace (L a)) := by
  let _ := hM.isUnit.invertible
  rw [reversedKraus, Matrix.trace_mul_cycle]
  simp [Matrix.trace_conjTranspose]

omit [Fintype k] in
lemma reversedKraus_traceless {M : Matrix n n ℂ} (hM : M.PosDef)
    (L : k → Matrix n n ℂ) (hL : ∀ a, Matrix.trace (L a) = 0) :
    ∀ a, Matrix.trace (reversedKraus M L a) = 0 := by
  intro a; rw [reversedKraus_trace hM, hL a]; simp

lemma generatorSharpMap_drift {M B : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) :
    generatorSharpMap M B L = noiseSharpMap M L +
      leftMulMap (M * (C113.drift B (C113.jumpIntensity L))ᴴ * M⁻¹) +
      rightMulMap (M⁻¹ * C113.drift B (C113.jumpIntensity L) * M) := by
  let _ := hM.isUnit.invertible
  apply LinearMap.ext; intro X
  rw [generatorSharpMap_apply, C113.generatorAdjoint_drift hB]
  simp only [LinearMap.add_apply, noiseSharpMap, LinearMap.comp_apply,
    gammaMap_apply, adjointNoiseMap_apply]
  change M * (((C113.drift B (C113.jumpIntensity L))ᴴ * (M⁻¹ * X * M⁻¹) +
      (M⁻¹ * X * M⁻¹) * C113.drift B (C113.jumpIntensity L)) +
      C113.noiseAdjoint L (M⁻¹ * X * M⁻¹)) * M =
    M * C113.noiseAdjoint L (M⁻¹ * X * M⁻¹) * M +
      (M * (C113.drift B (C113.jumpIntensity L))ᴴ * M⁻¹) * X +
      X * (M⁻¹ * C113.drift B (C113.jumpIntensity L) * M)
  simp [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
  abel

lemma generator_defect_drift {M B : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) :
    generatorMap B L - generatorSharpMap M B L =
      Centering.noiseDifference L (reversedKraus M L) +
      leftMulMap (C113.drift B (C113.jumpIntensity L) -
        M * (C113.drift B (C113.jumpIntensity L))ᴴ * M⁻¹) +
      rightMulMap ((C113.drift B (C113.jumpIntensity L))ᴴ -
        M⁻¹ * C113.drift B (C113.jumpIntensity L) * M) := by
  rw [generatorSharpMap_drift hM hB, noiseSharpMap_eq_reversed hM.isHermitian]
  apply LinearMap.ext; intro X
  simp only [LinearMap.sub_apply, LinearMap.add_apply, generatorMap_apply,
    Centering.noiseDifference]
  change C113.generator B L X - (C113.noiseMap (reversedKraus M L) X +
      (M * (C113.drift B (C113.jumpIntensity L))ᴴ * M⁻¹) * X +
      X * (M⁻¹ * C113.drift B (C113.jumpIntensity L) * M)) =
    C113.noiseMap L X - C113.noiseMap (reversedKraus M L) X +
      (C113.drift B (C113.jumpIntensity L) - M * (C113.drift B (C113.jumpIntensity L))ᴴ * M⁻¹) * X +
      X * ((C113.drift B (C113.jumpIntensity L))ᴴ - M⁻¹ * C113.drift B (C113.jumpIntensity L) * M)
  rw [C113.generator_drift hB]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Critic2 Eq.C2.2 for the literal positive-M KMS adjoint, with actual
all-matrix/all-finite-ancilla diamond norms and the original centered gauge. -/
theorem kms_noise_defect_diamond_le_four [Nonempty n]
    {M B : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (hL : ∀ a, Matrix.trace (L a) = 0) :
    diamondNorm ((C113.noiseOperator L).toLinearMap - noiseSharpMap M L) ≤
      4 * diamondNorm (generatorMap B L - generatorSharpMap M B L) := by
  rw [generator_defect_drift hM hB, noiseSharpMap_eq_reversed hM.isHermitian]
  exact Centering.centered_noise_defect_diamond_le_four L (reversedKraus M L) hL
    (reversedKraus_traceless hM L hL) _ _

end C113.SchattenOne
