/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PrimitivePhysicalFlow
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! Vanishing centered noise rules out full-spin Gibbs convergence. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped Topology Matrix MatrixOrder ComplexOrder

namespace C113

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k]

omit [DecidableEq ι] in
/-- A strict-KMS generator has no surviving coherent motion if the full
centered GKSL jump list is zero. -/
theorem strict_kms_generator_zero_of_zero_jumps {M B : Matrix ι ι ℂ}
    (hM : M.PosDef) (J : k → Matrix ι ι ℂ) (hJ : ∀ a, J a = 0)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X)) :
    ∀ Y, generator B J Y = 0 := by
  classical
  let δ := fun X : Matrix ι ι ℂ => B * X - X * B
  have hG (X : Matrix ι ι ℂ) : generator B J X = -Complex.I • δ X := by
    simp [generator, noiseMap, jumpIntensity, hJ, δ]
  have hGa (X : Matrix ι ι ℂ) : generatorAdjoint B J X = Complex.I • δ X := by
    simp [generatorAdjoint, noiseAdjoint, jumpIntensity, hJ, δ]
  have hstat : δ (M * M) = 0 := by
    have h := hK (1 : Matrix ι ι ℂ)
    simp only [gamma, mul_one, generatorAdjoint_one, mul_zero, zero_mul] at h
    rw [hG] at h
    exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hcomm : B * M = M * B := by
    have hWB : Commute (M * M) B := (sub_eq_zero.mp hstat).symm
    have hs : Commute (CFC.sqrt (M * M)) B := hWB.cfcₙ_nnreal NNReal.sqrt
    rw [CFC.sqrt_mul_self M hM.posSemidef.nonneg] at hs
    exact hs.eq.symm
  have htransport (X : Matrix ι ι ℂ) : δ (gamma M X) = gamma M (δ X) := by
    change B * (M * X * M) - (M * X * M) * B = M * (B * X - X * B) * M
    calc
      _ = (B * M) * X * M - M * X * (M * B) := by noncomm_ring
      _ = (M * B) * X * M - M * X * (B * M) := by
        exact congrArg₂ (fun A C : Matrix ι ι ℂ => A * X * M - M * X * C)
          hcomm hcomm.symm
      _ = _ := by noncomm_ring
  have hvanish (X : Matrix ι ι ℂ) : δ (gamma M X) = 0 := by
    have h := hK X
    rw [hG, hGa, htransport] at h
    simp only [gamma, Matrix.mul_smul, Matrix.smul_mul] at h
    have htwice : (-Complex.I - Complex.I) • (M * δ X * M) = 0 := by
      rw [sub_smul, h, sub_self]
    have hnonzero : -Complex.I - Complex.I ≠ 0 := by
      rw [show -Complex.I - Complex.I = (-2 : ℂ) * Complex.I by ring]
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    rw [htransport]
    exact (smul_eq_zero.mp htwice).resolve_left hnonzero
  let _ := hM.isUnit.invertible
  intro Y
  have hY : gamma M (gamma M⁻¹ Y) = Y := by
    simp only [gamma, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, one_mul]
    rw [Matrix.mul_assoc Y M⁻¹ M, Matrix.inv_mul_of_invertible, mul_one]
  rw [← hY, hG, hvanish, smul_zero]

private theorem scalar_jumps_eq_zero_jumps (B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) (hJ : ∀ a, ∃ c : ℂ, J a = c • 1) :
    generator B J = generator B (0 : k → Matrix ι ι ℂ) ∧
      generatorAdjoint B J = generatorAdjoint B (0 : k → Matrix ι ι ℂ) := by
  choose c hc using hJ
  let q := ∑ a, star (c a) * c a
  have hQ : jumpIntensity J = q • (1 : Matrix ι ι ℂ) := by
    unfold jumpIntensity q
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [hc a, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    rw [mul_comm (c a) (star (c a))]
  have hN (X : Matrix ι ι ℂ) : noiseMap J X = q • X := by
    unfold noiseMap q
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [hc a, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, smul_smul]
  have hNa (X : Matrix ι ι ℂ) : noiseAdjoint J X = q • X := by
    unfold noiseAdjoint q
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [hc a, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    rw [mul_comm (c a) (star (c a))]
  constructor <;> funext X
  · simp only [generator, hQ, hN, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    simp only [noiseMap, jumpIntensity, Pi.zero_apply, Matrix.conjTranspose_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, smul_zero, sub_zero]
    module
  · simp only [generatorAdjoint, hQ, hNa, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    simp only [noiseAdjoint, jumpIntensity, Pi.zero_apply, Matrix.conjTranspose_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, smul_zero, sub_zero]
    module

/-- Arbitrary uncentered jump lists whose ordinary trace-centered parts
vanish induce the zero generator under strict KMS. -/
theorem strict_kms_generator_zero_of_trace_centered_jumps_zero {M B : Matrix ι ι ℂ}
    (hM : M.PosDef) (J : k → Matrix ι ι ℂ)
    (hJ : ∀ a, J a - ((J a).trace / (Fintype.card ι : ℂ)) • 1 = 0)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X)) :
    ∀ Y, generator B J Y = 0 := by
  obtain ⟨hG, hA⟩ := scalar_jumps_eq_zero_jumps B J
    (fun a => ⟨_, sub_eq_zero.mp (hJ a)⟩)
  rw [hG, hA] at hK
  rw [hG]
  exact strict_kms_generator_zero_of_zero_jumps hM 0 (fun _ => rfl) hK

omit [Fintype ι] in
private theorem basisProjector_posSemidef [Finite ι] (i : ι) :
    (Matrix.single i i (1 : ℂ)).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have h : (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single i i 1 = Matrix.single i i 1 := by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same]
    simp
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem zero_generator_no_common_limit [Nontrivial ι]
    (B : Matrix ι ι ℂ) (J : k → Matrix ι ι ℂ) (hG : ∀ Y, generator B J Y = 0) :
    ¬ ∃ ρ : Matrix ι ι ℂ, ∀ Y : Matrix ι ι ℂ, Y.PosSemidef → Y.trace = 1 →
      Tendsto (fun t : ℝ => exp ((t : ℂ) • stateGeneratorVecCoordinate B J) *ᵥ Matrix.vec Y)
        atTop (𝓝 (Matrix.vec ρ)) := by
  have hlin : stateGeneratorLinear B J = 0 := by
    apply LinearMap.ext
    intro Y
    exact hG Y
  have hzero : stateGeneratorVecCoordinate B J = 0 := by
    simp [stateGeneratorVecCoordinate, hlin]
  rintro ⟨ρ, hρ⟩
  have hsame (i : ι) : Matrix.vec (Matrix.single i i (1 : ℂ)) = Matrix.vec ρ := by
    have ht := hρ (Matrix.single i i 1) (basisProjector_posSemidef i)
      (Matrix.trace_single_eq_same i 1)
    simp only [hzero, smul_zero, exp_zero, Matrix.one_mulVec] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hp := congrFun ((hsame i).trans (hsame j).symm) (i, i)
  simp [Matrix.vec, Ne.symm hij] at hp

/-- A strict-KMS generator with a zero jump list keeps distinct input states fixed. -/
theorem strict_kms_zero_jumps_no_common_limit [Nontrivial ι] {M B : Matrix ι ι ℂ}
    (hM : M.PosDef) (J : k → Matrix ι ι ℂ) (hJ : ∀ a, J a = 0)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X)) :
    ¬ ∃ ρ : Matrix ι ι ℂ, ∀ Y : Matrix ι ι ℂ, Y.PosSemidef → Y.trace = 1 →
      Tendsto (fun t : ℝ => exp ((t : ℂ) • stateGeneratorVecCoordinate B J) *ᵥ Matrix.vec Y)
        atTop (𝓝 (Matrix.vec ρ)) :=
  zero_generator_no_common_limit B J (strict_kms_generator_zero_of_zero_jumps hM J hJ hK)

/-- A raw complete strict-KMS list with vanishing trace-centered jumps
fails primitivity on any spin Hilbert space of dimension at least two. -/
theorem strict_kms_trace_centered_jumps_zero_no_common_limit [Nontrivial ι]
    {M B : Matrix ι ι ℂ} (hM : M.PosDef) (J : k → Matrix ι ι ℂ)
    (hJ : ∀ a, J a - ((J a).trace / (Fintype.card ι : ℂ)) • 1 = 0)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X)) :
    ¬ ∃ ρ : Matrix ι ι ℂ, ∀ Y : Matrix ι ι ℂ, Y.PosSemidef → Y.trace = 1 →
      Tendsto (fun t : ℝ => exp ((t : ℂ) • stateGeneratorVecCoordinate B J) *ᵥ Matrix.vec Y)
        atTop (𝓝 (Matrix.vec ρ)) :=
  zero_generator_no_common_limit B J
    (strict_kms_generator_zero_of_trace_centered_jumps_zero hM J hJ hK)

end C113

end
