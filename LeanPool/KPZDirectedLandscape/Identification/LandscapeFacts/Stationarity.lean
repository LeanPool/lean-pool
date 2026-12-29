/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Transfer
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AirySheetInputs
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicStationarySymmetries

/-! # Time and spatial stationarity of the directed landscape

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.2 (1), (2); Dauvergne–Zhang
(arXiv:2412.13032v3), Lemma 2.6 (1), (2). For every law `P` with `IsDirectedLandscapeLaw P` and
all real `r, c`, as continuous functions on `DirectedLandscapeDomain` (DOV coordinates
`![x, y, s, t]`, start `x` at time `s`, end `y` at time `t`):

* `L(x, s; y, t) =d L(x, s + r; y, t + r)` (`map_landscapeTimeShift`);
* `L(x, s; y, t) =d L(x + c, s; y + c, t)` (`map_landscapeSpatialShift`). -/

public section

open MeasureTheory ProbabilityTheory

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The time translation of the landscape domain, `(x, s; y, t) ↦ (x, s + r; y, t + r)`. -/
@[expose] def landscapeDomainTimeShift (r : ℝ) :
    C(DirectedLandscapeDomain, DirectedLandscapeDomain) where
  toFun u := ⟨![u.val 0, u.val 1, u.val 2 + r, u.val 3 + r], by simpa using u.property⟩
  continuous_toFun := by
    have hc (j : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.val j :=
      (continuous_apply j).comp continuous_subtypeVal
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact (hc 2).add continuous_const
    · exact (hc 3).add continuous_const

/-- The time-shifted field `L(x, s + r; y, t + r)`. -/
@[expose] def landscapeTimeShift (r : ℝ) (g : C(DirectedLandscapeDomain, ℝ)) :
    C(DirectedLandscapeDomain, ℝ) :=
  g.comp (landscapeDomainTimeShift r)

/-- The time shift read at a point. -/
@[simp] theorem landscapeTimeShift_apply (r : ℝ) (g : C(DirectedLandscapeDomain, ℝ))
    (x y s t : ℝ) (h : s < t) :
    landscapeTimeShift r g (continuumMetricPoint x y s t h) =
      g (continuumMetricPoint x y (s + r) (t + r) (add_lt_add_left h r)) :=
  rfl

/-- The spatial translation of the landscape domain, `(x, s; y, t) ↦ (x + c, s; y + c, t)`. -/
@[expose] def landscapeDomainSpatialShift (c : ℝ) :
    C(DirectedLandscapeDomain, DirectedLandscapeDomain) where
  toFun u := ⟨![u.val 0 + c, u.val 1 + c, u.val 2, u.val 3], by simpa using u.property⟩
  continuous_toFun := by
    have hc (j : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.val j :=
      (continuous_apply j).comp continuous_subtypeVal
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (hc 0).add continuous_const
    · exact (hc 1).add continuous_const
    · exact hc 2
    · exact hc 3

/-- The spatially shifted field `L(x + c, s; y + c, t)`. -/
@[expose] def landscapeSpatialShift (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ)) :
    C(DirectedLandscapeDomain, ℝ) :=
  g.comp (landscapeDomainSpatialShift c)

/-- The spatial shift read at a point. -/
@[simp] theorem landscapeSpatialShift_apply (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ))
    (x y s t : ℝ) (h : s < t) :
    landscapeSpatialShift c g (continuumMetricPoint x y s t h) =
      g (continuumMetricPoint (x + c) (y + c) s t h) :=
  rfl

/-- Two time shifts compose to the shift by the sum. -/
theorem landscapeTimeShift_add (r r' : ℝ) (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeTimeShift r (landscapeTimeShift r' g) = landscapeTimeShift (r' + r) g := by
  apply landscape_ext_metricPoint
  intro x y s t hst
  simp only [landscapeTimeShift_apply]
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [continuumMetricPoint] <;> ring

/-- Two spatial shifts compose to the shift by the sum. -/
theorem landscapeSpatialShift_add (c c' : ℝ) (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeSpatialShift c (landscapeSpatialShift c' g) = landscapeSpatialShift (c' + c) g := by
  apply landscape_ext_metricPoint
  intro x y s t hst
  simp only [landscapeSpatialShift_apply]
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [continuumMetricPoint] <;> ring

/-- The time shift by `0` is the identity. -/
theorem landscapeTimeShift_zero (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeTimeShift 0 g = g :=
  landscape_ext_metricPoint fun x y s t hst => by simp

/-- The spatial shift by `0` is the identity. -/
theorem landscapeSpatialShift_zero (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeSpatialShift 0 g = g :=
  landscape_ext_metricPoint fun x y s t hst => by simp

/-- The time shift is continuous on the field space. -/
theorem continuous_landscapeTimeShift (r : ℝ) : Continuous (landscapeTimeShift r) :=
  ContinuousMap.continuous_precomp _

/-- The spatial shift is continuous on the field space. -/
theorem continuous_landscapeSpatialShift (c : ℝ) : Continuous (landscapeSpatialShift c) :=
  ContinuousMap.continuous_precomp _

/-- The time shift is a measurable embedding. -/
theorem measurableEmbedding_landscapeTimeShift (r : ℝ) :
    MeasurableEmbedding (landscapeTimeShift r) :=
  landscape_measurableEmbedding_of_inverse (continuous_landscapeTimeShift r)
    (continuous_landscapeTimeShift (-r))
    (fun g => by rw [landscapeTimeShift_add, add_neg_cancel, landscapeTimeShift_zero])
    (fun g => by rw [landscapeTimeShift_add, neg_add_cancel, landscapeTimeShift_zero])

/-- The spatial shift is a measurable embedding. -/
theorem measurableEmbedding_landscapeSpatialShift (c : ℝ) :
    MeasurableEmbedding (landscapeSpatialShift c) :=
  landscape_measurableEmbedding_of_inverse (continuous_landscapeSpatialShift c)
    (continuous_landscapeSpatialShift (-c))
    (fun g => by rw [landscapeSpatialShift_add, add_neg_cancel, landscapeSpatialShift_zero])
    (fun g => by rw [landscapeSpatialShift_add, neg_add_cancel, landscapeSpatialShift_zero])

/-- DOV Lemma 10.2 (1), time stationarity with a real parameter:
`L(x, s; y, t) =d L(x, s + r; y, t + r)` as continuous functions on `DirectedLandscapeDomain`. -/
theorem map_landscapeTimeShift {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (r : ℝ) : P.map (landscapeTimeShift r) = P := by
  refine map_eq_of_transfer hP _ (measurableEmbedding_landscapeTimeShift r)
    (fun i => ⟨(i.val.1 + r, i.val.2 + r), add_lt_add_left i.property r⟩) (fun _ => id)
    (fun _ => measurable_id) (fun g i => rfl) ?_ ?_ ?_
  · intro σ _ i
    rw [Measure.map_id]
    exact congrArg σ.toMeasure.map (continuumLandscapeScaleSheet_congr _ _ (by simp))
  · intro i j hij
    exact hij.imp (fun h => add_le_add_left h r) (fun h => add_le_add_left h r)
  · intro g hg x y t r' s htr hrs
    exact hg x y (t + r) (r' + r) (s + r) (add_lt_add_left htr r) (add_lt_add_left hrs r)

/-- DOV Lemma 10.2 (2), spatial stationarity with a real parameter:
`L(x, s; y, t) =d L(x + c, s; y + c, t)` as continuous functions on `DirectedLandscapeDomain`. -/
theorem map_landscapeSpatialShift {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (c : ℝ) : P.map (landscapeSpatialShift c) = P := by
  refine map_eq_of_transfer hP _ (measurableEmbedding_landscapeSpatialShift c) id
    (fun _ => airySheetDiagonalShift c) (fun _ => measurable_airySheet_diagonalShift c)
    (fun g i => rfl) ?_ (fun _ _ h => h) ?_
  · intro σ hσ i
    exact landscapeSheet_diagonal_scaled_law σ (isAirySheet_diagonalShift hσ) _ _ c
  · intro g hg x y t r s htr hrs
    obtain ⟨hle, z, hz⟩ := hg (x + c) (y + c) t r s htr hrs
    refine ⟨fun w => hle (w + c), z - c, ?_⟩
    simpa only [landscapeSpatialShift_apply, sub_add_cancel] using hz

end KPZIdentification.LandscapeFacts

end
