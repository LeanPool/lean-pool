/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Scaling
public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Stationarity
public import LeanPool.KPZDirectedLandscape.Identification.Transport.FieldEquiv

import LeanPool.KPZDirectedLandscape.Identification.Transport.Coordinates

/-!
# Time shift and 1:2:3 rescaling of fields

For a shift `s` and a factor `q > 0`, `rescaleStepField s q` sends a field `K` to
`(x, a; y, b) ↦ q⁻¹ K(q² x, s + q³ a; q² y, s + q³ b)`. On transported DOV landscapes it is the
composition of DOV's time shift by `s` and 1:2:3 rescaling by `q⁻¹`, so the transported DOV law
is invariant (Dauvergne–Ortmann–Virág Lemma 10.2 (1), (5); `map_landscapeTimeShift`,
`map_landscapeScale`).
-/

public section

open MeasureTheory

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.LandscapeFacts
  PathLaws.DL PathLaws.DL.Draft

/-- The point map `(x, a; y, b) ↦ (q² x, s + q³ a; q² y, s + q³ b)` of `R⁴↑`. -/
@[expose] noncomputable def rescaleStepPoint (s q : ℝ) (hq : 0 < q) : C(R4up, R4up) where
  toFun p := ⟨(q ^ 2 * p.val.1, s + q ^ 3 * p.val.2.1, q ^ 2 * p.val.2.2.1, s + q ^ 3 *
      p.val.2.2.2), by
    have h := mul_lt_mul_of_pos_left p.property (pow_pos hq 3)
    simpa using h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : R4up => p.val := continuous_subtypeVal
    refine (continuous_const.mul (continuous_fst.comp h1)).prodMk ?_
    refine (continuous_const.add (continuous_const.mul (continuous_fst.comp
      (continuous_snd.comp h1)))).prodMk ?_
    exact (continuous_const.mul (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp h1)))).prodMk (continuous_const.add (continuous_const.mul
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp h1)))))

/-- The shifted and rescaled field `q⁻¹ K(q² x, s + q³ a; q² y, s + q³ b)`. -/
@[expose] noncomputable def rescaleStepField (s q : ℝ) (hq : 0 < q) (K : Field) : Field :=
  q⁻¹ • K.comp (rescaleStepPoint s q hq)

theorem rescaleStep_time_lt (s q : ℝ) (hq : 0 < q) {a b : ℝ} (hab : a < b) :
    s + q ^ 3 * a < s + q ^ 3 * b := by
  have := mul_lt_mul_of_pos_left hab (pow_pos hq 3)
  linarith

/-- The rescaled field read at a point. -/
theorem fieldAt_rescaleStepField (s q : ℝ) (hq : 0 < q) (K : Field) {a b : ℝ} (hab : a < b)
    (x y : ℝ) :
    fieldAt (rescaleStepField s q hq K) a b hab x y =
      q⁻¹ * fieldAt K (s + q ^ 3 * a) (s + q ^ 3 * b) (rescaleStep_time_lt s q hq hab)
        (q ^ 2 * x) (q ^ 2 * y) :=
  rfl

theorem continuous_rescaleStepField (s q : ℝ) (hq : 0 < q) :
    Continuous (rescaleStepField s q hq) :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)

theorem measurable_rescaleStepField (s q : ℝ) (hq : 0 < q) :
    Measurable (rescaleStepField s q hq) :=
  (continuous_rescaleStepField s q hq).measurable

/-- The DOV-side map: time shift by `s`, then 1:2:3 rescaling by `q⁻¹`. -/
@[expose] noncomputable def rescaleStepDOV (s q : ℝ) (hq : 0 < q)
    (g : C(DirectedLandscapeDomain, ℝ)) : C(DirectedLandscapeDomain, ℝ) :=
  landscapeScale q⁻¹ (inv_pos.mpr hq) (landscapeTimeShift s g)

/-- On transported landscapes the field rescaling is the DOV-side map. -/
theorem rescaleStepField_dovToField (s q : ℝ) (hq : 0 < q) (g : C(DirectedLandscapeDomain, ℝ)) :
    rescaleStepField s q hq (dovToField g) = dovToField (rescaleStepDOV s q hq g) := by
  ext p
  change q⁻¹ * g (r4upToDOV (rescaleStepPoint s q hq p)) =
    q⁻¹ * g (landscapeDomainTimeShift s (landscapeDomainScale q⁻¹ (inv_pos.mpr hq) (r4upToDOV p)))
  congr 2
  apply Subtype.ext
  funext i
  fin_cases i <;>
    simp [r4upToDOV, rescaleStepPoint, landscapeDomainScale, landscapeDomainTimeShift] <;> ring

theorem rescaleStepField_eq_comp (s q : ℝ) (hq : 0 < q) :
    rescaleStepField s q hq = dovToField ∘ rescaleStepDOV s q hq ∘ fieldToDOV := by
  funext K
  conv_lhs => rw [← dovToField_fieldToDOV K]
  exact rescaleStepField_dovToField s q hq _

theorem measurableEmbedding_rescaleStepDOV (s q : ℝ) (hq : 0 < q) :
    MeasurableEmbedding (rescaleStepDOV s q hq) :=
  (measurableEmbedding_landscapeScale q⁻¹ (inv_pos.mpr hq)).comp
    (measurableEmbedding_landscapeTimeShift s)

/-- The field rescaling is a measurable embedding. -/
theorem measurableEmbedding_rescaleStepField (s q : ℝ) (hq : 0 < q) :
    MeasurableEmbedding (rescaleStepField s q hq) := by
  rw [rescaleStepField_eq_comp]
  exact measurableEmbedding_dovToField.comp ((measurableEmbedding_rescaleStepDOV s q hq).comp
    dovFieldMeasurableEquiv.symm.measurableEmbedding)

/-- The DOV landscape law is invariant under the DOV-side map. -/
theorem map_rescaleStepDOV {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (s q : ℝ) (hq : 0 < q) :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).map (rescaleStepDOV s q hq) = P := by
  have h1 := congrArg ProbabilityMeasure.toMeasure (map_landscapeTimeShift hP s)
  have h2 := congrArg ProbabilityMeasure.toMeasure (map_landscapeScale hP q⁻¹ (inv_pos.mpr hq))
  simp only [ProbabilityMeasure.toMeasure_map] at h1 h2
  change Measure.map (landscapeScale q⁻¹ (inv_pos.mpr hq) ∘ landscapeTimeShift s) _ = _
  rw [← Measure.map_map (continuous_landscapeScale _ _).measurable
    (continuous_landscapeTimeShift s).measurable, h1, h2]

/-- **The transported DOV law is invariant under time shift and 1:2:3 rescaling.** -/
theorem map_rescaleStepField_dovFieldLaw {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (s q : ℝ) (hq : 0 < q) :
    (dovFieldLaw P : Measure Field).map (rescaleStepField s q hq) = dovFieldLaw P := by
  have hD : Measurable (rescaleStepDOV s q hq) := (measurableEmbedding_rescaleStepDOV s q
    hq).measurable
  rw [toMeasure_dovFieldLaw, Measure.map_map (measurable_rescaleStepField s q hq)
    dovToField.continuous.measurable]
  have hcomp : rescaleStepField s q hq ∘ dovToField = dovToField ∘ rescaleStepDOV s q hq := by
    funext g
    exact rescaleStepField_dovToField s q hq g
  rw [hcomp, ← Measure.map_map dovToField.continuous.measurable hD, map_rescaleStepDOV hP s q hq]

end KPZIdentification.DZ

end
