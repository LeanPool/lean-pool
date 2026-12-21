/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt
public import LeanPool.KPZDirectedLandscape.Identification.Transport.FieldEquiv
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface

/-!
# Two-time spatial slices: host and DOV

The host reads a field `K` between times `s < t` as the sheet `(x, y) ↦ K(x, s; y, t)`
(the map inside `increment_independent`, and `fieldAt`). DOV reads a landscape `g` between
times `s < t` as `continuumLandscapeSlab s t`. Under `dovToField` the two readings agree.
-/

public section

open MeasureTheory

namespace KPZIdentification.Transport

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

/-- The spatial points `(x, s; y, t)` of the field space between two fixed times. -/
@[expose] def slabPoint (s t : ℝ) (hst : s < t) : C(ℝ × ℝ, R4up) :=
  ⟨fun z => ⟨(z.1, s, z.2, t), hst⟩, by fun_prop⟩

/-- The host's two-time spatial slice of a field, `(x, y) ↦ K(x, s; y, t)`. This is the map
inside `increment_independent`. -/
@[expose] def fieldSlab (s t : ℝ) (hst : s < t) : C(Field, C(ℝ × ℝ, ℝ)) :=
  ContinuousMap.compRightContinuousMap ℝ (slabPoint s t hst)

/-- The slice in the inline form used by `increment_independent`. -/
theorem fieldSlab_eq_comp (s t : ℝ) (hst : s < t) (K : Field) :
    fieldSlab s t hst K = K.comp ⟨fun z => ⟨(z.1, s, z.2, t), hst⟩, by fun_prop⟩ :=
  rfl

@[simp] theorem fieldSlab_apply (s t : ℝ) (hst : s < t) (K : Field) (z : ℝ × ℝ) :
    fieldSlab s t hst K z = fieldAt K s t hst z.1 z.2 :=
  rfl

theorem measurable_fieldSlab (s t : ℝ) (hst : s < t) : Measurable (fieldSlab s t hst) :=
  (fieldSlab s t hst).continuous.measurable

/-- `fieldAt` of a transported landscape is the DOV landscape at `continuumMetricPoint`. -/
@[simp] theorem fieldAt_dovToField (g : C(DirectedLandscapeDomain, ℝ)) (s t : ℝ) (hst : s < t)
    (x y : ℝ) : fieldAt (dovToField g) s t hst x y = g (continuumMetricPoint x y s t hst) :=
  rfl

/-- `fieldAt` of a field is its DOV reading at `continuumMetricPoint`. -/
theorem fieldAt_eq_fieldToDOV (K : Field) (s t : ℝ) (hst : s < t) (x y : ℝ) :
    fieldAt K s t hst x y = fieldToDOV K (continuumMetricPoint x y s t hst) :=
  rfl

@[simp] theorem continuumLandscapeSlab_apply (s t : ℝ) (hst : s < t)
    (g : C(DirectedLandscapeDomain, ℝ)) (z : ℝ × ℝ) :
    continuumLandscapeSlab s t hst g z = g (continuumMetricPoint z.1 z.2 s t hst) :=
  rfl

/-- **Slice dictionary.** The host slice of a transported landscape is DOV's slab. -/
@[simp] theorem fieldSlab_dovToField (s t : ℝ) (hst : s < t)
    (g : C(DirectedLandscapeDomain, ℝ)) :
    fieldSlab s t hst (dovToField g) = continuumLandscapeSlab s t hst g :=
  rfl

theorem fieldSlab_comp_dovToField (s t : ℝ) (hst : s < t) :
    fieldSlab s t hst ∘ dovToField = continuumLandscapeSlab s t hst :=
  rfl

/-- DOV's slab of a field read in DOV coordinates is the host slice. -/
@[simp] theorem continuumLandscapeSlab_fieldToDOV (s t : ℝ) (hst : s < t) (K : Field) :
    continuumLandscapeSlab s t hst (fieldToDOV K) = fieldSlab s t hst K :=
  rfl

theorem continuous_continuumLandscapeSlab (s t : ℝ) (hst : s < t) :
    Continuous (continuumLandscapeSlab s t hst) :=
  (fieldSlab s t hst).continuous.comp dovToField.continuous

theorem measurable_continuumLandscapeSlab (s t : ℝ) (hst : s < t) :
    Measurable (continuumLandscapeSlab s t hst) :=
  (continuous_continuumLandscapeSlab s t hst).measurable

/-- The law of a host slice under `dovFieldLaw P` is the law of DOV's slab under `P`. -/
theorem map_fieldSlab_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (s t : ℝ) (hst : s < t) :
    (dovFieldLaw P : Measure Field).map (fieldSlab s t hst) =
      (P : Measure C(DirectedLandscapeDomain, ℝ)).map (continuumLandscapeSlab s t hst) :=
  map_dovFieldLaw P (measurable_fieldSlab s t hst)

end KPZIdentification.Transport

end
