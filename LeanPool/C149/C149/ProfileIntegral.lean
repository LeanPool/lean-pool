/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals of exponential threshold profiles

A single threshold profile integrates to a logarithm. The weighted finite profile
then integrates termwise.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace C149.ProfileIntegral

/-- The indicator that `p` lies at or below the exponential threshold at energy `E`. -/
def scalarLowProfile (p E : ℝ) : ℝ :=
  if p ≤ Real.exp (-E) then 1 else 0

theorem scalarLowProfile_eq_indicator (p E : ℝ) (hp : 0 < p) :
    scalarLowProfile p E = (Iic (-Real.log p)).indicator (fun _ : ℝ => (1 : ℝ)) E := by
  have hiff : p ≤ Real.exp (-E) ↔ E ≤ -Real.log p := by
    rw [← Real.log_le_iff_le_exp hp]
    constructor <;> intro h <;> linarith
  simp [scalarLowProfile, Set.indicator, hiff, Set.mem_Iic]

theorem scalarLowProfile_integral (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫ E in Ici (0 : ℝ), scalarLowProfile p E) = -Real.log p := by
  have hlog : 0 ≤ -Real.log p := by
    have := Real.log_nonpos hp.le hp1
    linarith
  have hfun : scalarLowProfile p =
      (Iic (-Real.log p)).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext E
    exact scalarLowProfile_eq_indicator p E hp
  rw [hfun]
  rw [setIntegral_indicator measurableSet_Iic]
  have hset : Ici (0 : ℝ) ∩ Iic (-Real.log p) = Icc 0 (-Real.log p) := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc]
  rw [hset, setIntegral_const, Measure.real_def, Real.volume_Icc]
  simp [hlog]

theorem scalarLowProfile_integrableOn (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    IntegrableOn (scalarLowProfile p) (Ici (0 : ℝ)) := by
  have hlog : 0 ≤ -Real.log p := by
    have := Real.log_nonpos hp.le hp1
    linarith
  have hset : Ici (0 : ℝ) ∩ Iic (-Real.log p) = Icc 0 (-Real.log p) := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc]
  have hset' : Iic (-Real.log p) ∩ Ici (0 : ℝ) = Icc 0 (-Real.log p) := by
    rw [Set.inter_comm, hset]
  have hfun : scalarLowProfile p =
      (Iic (-Real.log p)).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext E
    exact scalarLowProfile_eq_indicator p E hp
  rw [hfun]
  rw [integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet, hset']
  exact integrableOn_const measure_Icc_lt_top.ne

/-- The weighted finite sum of the scalar exponential threshold profiles. -/
def weightedLowProfile {n : Type*} [Fintype n]
    (p w : n → ℝ) (E : ℝ) : ℝ :=
  ∑ i, w i * scalarLowProfile (p i) E

/-- The exact finite-dimensional spectral layer-cake formula in eigenvalue
coordinates. Positivity rules out infinite kernel contributions, and the
unit upper bound puts the logarithmic thresholds in the nonnegative half-line. -/
theorem weightedLowProfile_integral {n : Type*} [Fintype n]
    (p w : n → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    (∫ E in Ici (0 : ℝ), weightedLowProfile p w E) =
      ∑ i, w i * (-Real.log (p i)) := by
  unfold weightedLowProfile
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, scalarLowProfile_integral (p i) (hp i) (hp1 i)]
  · intro i _
    exact (scalarLowProfile_integrableOn (p i) (hp i) (hp1 i)).const_mul (w i)

end C149.ProfileIntegral
