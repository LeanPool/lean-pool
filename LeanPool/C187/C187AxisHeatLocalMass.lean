/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditiveAxisMass
public import LeanPool.C187.C187KatoLift
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Axis heat local mass -/

@[expose] public section

open Filter MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal Topology

namespace C187.PassB

noncomputable section

/-- The one-axis Gaussian moment of the relative displacement law. -/
def axisAbsoluteHeatAverage (f : ℝ → ℝ) (t x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal |f y| ∂gaussianReal x (t.toNNReal + t.toNNReal)

private theorem axisAbsoluteHeatAverage_eq_centered (f : ℝ → ℝ) (hf : Measurable f)
    (t x : ℝ) :
    axisAbsoluteHeatAverage f t x =
      ∫⁻ y, ENNReal.ofReal |f (x+y)| ∂gaussianReal 0 (t.toNNReal + t.toNNReal) := by
  unfold axisAbsoluteHeatAverage
  rw [← show (gaussianReal 0 (t.toNNReal + t.toNNReal)).map (fun y => x+y) =
    gaussianReal x (t.toNNReal + t.toNNReal) by rw [gaussianReal_map_const_add, zero_add]]
  exact lintegral_map ((continuous_abs.measurable.comp hf).ennreal_ofReal) (by fun_prop)

/-- Averaging the heat moment over a unit ball costs only the uniform local
axis mass. The Gaussian time is arbitrary because the centered law has mass one. -/
theorem lintegral_axisAbsoluteHeatAverage_unitBall_le {f : ℝ → ℝ}
    (hf : Measurable f) (hLocal : LocallyIntegrable f volume)
    {B : ℝ} (hB : ∀ x : ℝ, (∫ y in closedBall x 1, |f y|) ≤ B) (t : ℝ) :
    (∫⁻ x in closedBall (0 : ℝ) 1, axisAbsoluteHeatAverage f t x) ≤ ENNReal.ofReal B := by
  let I := closedBall (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let ν := gaussianReal 0 (t.toNNReal + t.toNNReal)
  let F (r : ℝ × ℝ) := ENNReal.ofReal |f (r.1+r.2)|
  have hF : Measurable F := (continuous_abs.measurable.comp (hf.comp
      (measurable_fst.add measurable_snd))).ennreal_ofReal
  simp_rw [axisAbsoluteHeatAverage_eq_centered f hf]
  change (∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ) ≤ _
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hShift (y : ℝ) :
      (∫⁻ x, F (x,y) ∂μ) = ∫⁻ x in closedBall y 1, ENNReal.ofReal |f x| := by
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight y
    have he : MeasurePreserving e := measurePreserving_add_right (volume : Measure ℝ) y
    have hi : e '' I = closedBall y 1 := by
      ext x
      change (∃ z ∈ I, z+y = x) ↔ _
      constructor
      · rintro ⟨z,hz,rfl⟩
        simpa [I, mem_closedBall, Real.dist_eq, add_sub_cancel_right, sub_zero] using hz
      · intro hx
        refine ⟨x-y, ?_, sub_add_cancel _ _⟩
        simpa [I, mem_closedBall, Real.dist_eq, sub_zero] using hx
    have hmap : μ.map e = (volume : Measure ℝ).restrict (closedBall y 1) := by
      ext S hS
      rw [Measure.map_apply e.measurable hS, Measure.restrict_apply hS]
      change volume.restrict I (e ⁻¹' S) = volume (S ∩ closedBall y 1)
      rw [Measure.restrict_apply (e.measurable hS), ← he.map_eq,
        Measure.map_apply e.measurable (hS.inter measurableSet_closedBall), ← hi, preimage_inter,
        preimage_image_eq _ e.injective, he.map_eq]
    rw [← hmap]
    exact (lintegral_map (show Measurable (fun x => ENNReal.ofReal |f x|) from
      (continuous_abs.measurable.comp hf).ennreal_ofReal) e.measurable).symm
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂ν := by
      apply lintegral_mono
      intro y
      change (∫⁻ x, F (x,y) ∂μ) ≤ _
      rw [hShift]
      have hInt := (hLocal.integrableOn_isCompact (isCompact_closedBall y 1)).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x => abs_nonneg (f x))]
      exact ENNReal.ofReal_le_ofReal (hB y)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end

end C187.PassB
