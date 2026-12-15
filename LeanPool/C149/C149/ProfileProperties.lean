/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProfileIntegral

/-! Bounds and integrability for the scalar low-profile indicator. -/

@[expose] public section


noncomputable section
open MeasureTheory Set

namespace C149.ProfileIntegral

theorem scalarLowProfile_zero_one (p E : ℝ) :
    0 ≤ scalarLowProfile p E ∧ scalarLowProfile p E ≤ 1 := by
  simp only [scalarLowProfile]
  split_ifs <;> simp

theorem scalarLowProfile_measurable (p : ℝ) :
    Measurable (scalarLowProfile p) := by
  unfold scalarLowProfile
  have hE : Measurable (fun E : ℝ => Real.exp (-E)) := by fun_prop
  exact Measurable.ite (measurableSet_le measurable_const hE)
    measurable_const measurable_const

theorem weightedLowProfile_measurable {n : Type*} [Fintype n]
    (p w : n → ℝ) : Measurable (weightedLowProfile p w) := by
  unfold weightedLowProfile
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (scalarLowProfile_measurable (p i))

theorem weightedLowProfile_integrableOn {n : Type*} [Fintype n]
    (p w : n → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    IntegrableOn (weightedLowProfile p w) (Ici (0 : ℝ)) := by
  unfold weightedLowProfile
  apply integrable_finsetSum
  intro i _
  exact (scalarLowProfile_integrableOn (p i) (hp i) (hp1 i)).const_mul (w i)

theorem weightedLowProfile_zero_one {n : Type*} [Fintype n]
    (p w : n → ℝ) (hw : ∀ i, 0 ≤ w i) (htr : ∑ i, w i = 1)
    (E : ℝ) :
    0 ≤ weightedLowProfile p w E ∧ weightedLowProfile p w E ≤ 1 := by
  unfold weightedLowProfile
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (scalarLowProfile_zero_one (p i) E).1
  · calc
      ∑ i, w i * scalarLowProfile (p i) E ≤ ∑ i, w i := by
        apply Finset.sum_le_sum
        intro i _
        simpa using mul_le_of_le_one_right (hw i)
          (scalarLowProfile_zero_one (p i) E).2
      _ = 1 := htr


end C149.ProfileIntegral
