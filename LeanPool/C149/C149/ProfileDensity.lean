/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProfileMatrix
public import LeanPool.C149.C149.ProfileProperties
public import LeanPool.C149.C149.EnergyWeight

/-!
Density-matrix spectral weights and the corresponding layer-cake integral.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder

namespace C149.ProfileIntegral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real diagonal entries of the comparison matrix in the reference eigenbasis. -/
def matrixWeights {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (C : Matrix n n ℂ) (i : n) : ℝ :=
  (((hS.eigenvectorUnitary : Matrix n n ℂ)ᴴ * C *
    (hS.eigenvectorUnitary : Matrix n n ℂ)) i i).re

theorem matrixLowProfile_eq_weighted {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (C : Matrix n n ℂ) (E : ℝ) :
    matrixLowProfile hS C E =
      weightedLowProfile hS.eigenvalues (matrixWeights hS C) E := by
  rw [matrixLowProfile_eq_sum]
  simp only [weightedLowProfile, scalarLowProfile, matrixWeights,
    mul_ite, mul_one, mul_zero]

theorem matrixLowProfile_measurable {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (C : Matrix n n ℂ) : Measurable (matrixLowProfile hS C) := by
  have hfun : matrixLowProfile hS C =
      weightedLowProfile hS.eigenvalues (matrixWeights hS C) := by
    funext E
    exact matrixLowProfile_eq_weighted hS C E
  rw [hfun]
  exact weightedLowProfile_measurable _ _

theorem matrixLowProfile_integrableOn {S : Matrix n n ℂ} (hS : S.PosDef)
    (C : Matrix n n ℂ) (hTr : C003B.PositiveTrace.rTr S = 1) :
    IntegrableOn (matrixLowProfile hS.isHermitian C) (Ici (0 : ℝ)) := by
  have hfun : matrixLowProfile hS.isHermitian C =
      weightedLowProfile hS.isHermitian.eigenvalues
        (matrixWeights hS.isHermitian C) := by
    funext E
    exact matrixLowProfile_eq_weighted hS.isHermitian C E
  rw [hfun]
  exact weightedLowProfile_integrableOn _ _ (fun i => hS.eigenvalues_pos i)
    (density_eigenvalues_le_one hS hTr)

theorem matrixLowProfile_zero_one {S : Matrix n n ℂ} (hS : S.IsHermitian)
    {C : Matrix n n ℂ} (hC : C.PosSemidef)
    (hTr : C003B.PositiveTrace.rTr C = 1) (E : ℝ) :
    0 ≤ matrixLowProfile hS C E ∧ matrixLowProfile hS C E ≤ 1 := by
  let P := C149.SpectralGap.lowSpectralProjection hS (Real.exp (-E))
  have hP : P.IsHermitian := by
    exact C003B.BlockGap.spectralProjection_hermitian hS _
  have hP2 : P * P = P := by
    exact C003B.BlockGap.spectralProjection_idempotent hS _
  have hlo : 0 ≤ C003B.PositiveTrace.rTr (C * P) := by
    change 0 ≤ C003B.BlockGap.rTr (C * P)
    exact C003B.BlockGap.rTr_mul_nonneg hC
      (C003B.BlockGap.projection_posSemidef hP hP2)
  have hhi : 0 ≤ C003B.PositiveTrace.rTr (C * (1-P)) := by
    change 0 ≤ C003B.BlockGap.rTr (C * (1-P))
    exact C003B.BlockGap.rTr_mul_nonneg hC
      (C003B.BlockGap.complement_projection_posSemidef hP hP2)
  rw [mul_sub, mul_one, C003B.PositiveTrace.rTr_sub, hTr] at hhi
  exact ⟨hlo, by change C003B.PositiveTrace.rTr (C*P) ≤ 1; linarith⟩

/-- The leading DRE24 Section 5 profile term, with the literal matrix
spectral projector and exact CFC-log cross entropy. This combines (5.1),
(5.3), and (5.4); the output bound (5.2) and its error integrals remain
separate obligations before (5.5). -/
theorem matrixLowProfile_weighted_tail_bound
    {S C : Matrix n n ℂ} (hS : S.PosDef) (hC : C.PosSemidef)
    (hSTr : C003B.PositiveTrace.rTr S = 1)
    (hCTr : C003B.PositiveTrace.rTr C = 1)
    (L0 : ℝ) (hL0 : 6 ≤ L0) (hE0 : 0 < C149.thresholdEnergy L0) :
    (∫ L in Ici L0,
      (1 + 1/L) * matrixLowProfile hS.isHermitian C
        (C149.thresholdEnergy L)) ≤
      matrixCrossEntropy S C +
        4 * Real.log
          (1 + matrixCrossEntropy S C / C149.thresholdEnergy L0) := by
  let f : ℝ → ℝ := matrixLowProfile hS.isHermitian C
  let X : ℝ := matrixCrossEntropy S C
  have hAll : IntegrableOn f (Ici (0 : ℝ)) :=
    matrixLowProfile_integrableOn hS C hSTr
  have hE0nonneg : 0 ≤ C149.thresholdEnergy L0 := hE0.le
  have hsubset : Ici (C149.thresholdEnergy L0) ⊆ Ici (0 : ℝ) :=
    Ici_subset_Ici.mpr hE0nonneg
  have hTail : IntegrableOn f (Ici (C149.thresholdEnergy L0)) :=
    hAll.mono_set hsubset
  have hX : 0 ≤ X := by
    rw [show X = ∫ E in Ici (0 : ℝ), f E from
      (densityLowProfile_integral_eq_crossEntropy hS C hSTr).symm]
    exact setIntegral_nonneg measurableSet_Ici
      (fun E _ => (matrixLowProfile_zero_one hS.isHermitian hC hCTr E).1)
  have hMass : (∫ E in Ici (C149.thresholdEnergy L0), f E) ≤ X := by
    rw [show X = ∫ E in Ici (0 : ℝ), f E from
      (densityLowProfile_integral_eq_crossEntropy hS C hSTr).symm]
    apply setIntegral_mono_set hAll
    · exact Filter.Eventually.of_forall
        (fun E => (matrixLowProfile_zero_one hS.isHermitian hC hCTr E).1)
    · exact Filter.Eventually.of_forall (fun E hE => hsubset hE)
  exact C149.threshold_change_of_variables_log_bound f L0 X hL0 hE0 hX
    (matrixLowProfile_measurable hS.isHermitian C) hTail
    (fun E _ => matrixLowProfile_zero_one hS.isHermitian hC hCTr E)
    hMass


end C149.ProfileIntegral
