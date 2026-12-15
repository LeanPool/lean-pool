/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import LeanPool.FPPFluctuations.Tube.Geometry

/-! # Exact time stationarity of the prelimit array -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory FPPFluctuations.Strip

namespace FPPFluctuations.Arr

universe u

attribute [local instance] NoiseModel.measurableSpace

private theorem translate_pt (a t y : ℝ) :
    AffineIsometryEquiv.constVAdd ℝ (Pt 1) (a • e₁) (pt t y) = pt (t + a) y := by
  change a • e₁ + pt t y = pt (t + a) y
  rw [← FPPFluctuations.Tube.tube_pt_eta (a • e₁ + pt t y)]
  congr 1
  · simp [Pt.lon_add, add_comm]
  · simp [FPPFluctuations.Strip.trv, pt, Pt.tr_add, Pt.tr_smul]

/-- Exact time stationarity of the prelimit law (translation invariance, `Setting.covariant`). -/
theorem prelimLaw_map_timeShift (X : Setting.{u} 1) (L A : ℝ) (r : ℚ) :
    ((prelimLaw X L A : ProbabilityMeasure FieldArray) : Measure FieldArray).map (timeShift r) =
      prelimLaw X L A := by
  let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (((r : ℝ) * L) • e₁)
  have hg : IsProperRigidMotion g := Infra.TimeConstant.isProperRigidMotion_translation _
  have hact := X.measurePreserving_act g hg
  have hshift : (timeShift r ∘ prelimField X L A) ∘ X.act g = prelimField X L A := by
    funext ω p
    ext z
    change prelimReal X L A (X.act g ω) (↑(p.u + r)) (↑(p.v + r)) z =
      prelimReal X L A ω p.u p.v z
    simp only [prelimReal, Rat.cast_add, add_mul, add_sub_add_right_eq_sub]
    rw [← translate_pt, ← translate_pt]
    rw [Infra.TimeConstant.setting_passTime_covariant X g hg]
  change ((X.P.map (prelimField X L A)).map (timeShift r)) = _
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_timeShift r).measurable.aemeasurable
    (aemeasurable_prelimField X L A)]
  have hmeas : AEMeasurable (timeShift r ∘ prelimField X L A) (X.P.map (X.act g)) := by
    rw [hact.map_eq]
    exact (continuous_timeShift r).measurable.comp_aemeasurable (aemeasurable_prelimField X L A)
  calc
    _ = ((X.P.map (X.act g)).map (timeShift r ∘ prelimField X L A)) := by rw [hact.map_eq]
    _ = X.P.map ((timeShift r ∘ prelimField X L A) ∘ X.act g) :=
      AEMeasurable.map_map_of_aemeasurable hmeas hact.aemeasurable
    _ = _ := congrArg (fun f => X.P.map f) hshift

end FPPFluctuations.Arr
