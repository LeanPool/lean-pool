/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.PathCentering
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Centered bridge law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- The centering convention preceding `lem:BBest` defines a Borel measurable map on
the continuous-path space. -/
theorem measurable_centeredPath :
    ∀ {s t : ℝ} (h : s < t), Measurable (centeredPath h) := by
  intro s t h
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun X : C(↥(Set.Icc s t), ℝ) => X u -
    ((t - u.val) / (t - s) * X ⟨s, le_rfl, h.le⟩ +
      (u.val - s) / (t - s) * X ⟨t, h.le, le_rfl⟩))
  fun_prop

private theorem centeredPath_brownianBridgePath :
    ∀ {s t : ℝ} (h : s < t) (y x : ℝ) (w : C(ℝ≥0, ℝ)),
      w 0 = 0 →
        centeredPath h (brownianBridgePath h y x w) =
          brownianBridgePath h 0 0 w := by
  intro s t h y x w hw
  ext u
  change brownianBridgePath h y x w u -
    ((t - u.val) / (t - s) * brownianBridgePath h y x w ⟨s, le_rfl, h.le⟩ +
      (u.val - s) / (t - s) * brownianBridgePath h y x w ⟨t, h.le, le_rfl⟩) =
        brownianBridgePath h 0 0 w u
  -- Subtract the affine interpolation of the shared endpoint identities.
  rw [brownianBridgePath_start h y x w hw, brownianBridgePath_end h y x w]
  change (w ⟨u.val - s, sub_nonneg.mpr u.property.1⟩ -
    (u.val - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr h.le⟩ +
    y + (u.val - s) / (t - s) * (x - y)) -
    ((t - u.val) / (t - s) * y + (u.val - s) / (t - s) * x) =
      w ⟨u.val - s, sub_nonneg.mpr u.property.1⟩ -
        (u.val - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr h.le⟩ +
        0 + (u.val - s) / (t - s) * (0 - 0)
  have hc : (t - u.val) / (t - s) = 1 - (u.val - s) / (t - s) := by
    field_simp [ne_of_gt (sub_pos.mpr h)]
    ring
  rw [hc]
  ring

/-- The third conclusion of `lem:BBest`: centering under the convention preceding it
gives the zero-endpoint bridge law, arXiv:2208.11255v3. -/
theorem map_centeredPath_brownianBridgeLaw_provider :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ {s t : ℝ} (h : s < t) (y x : ℝ),
        (brownianBridgeLaw h y x W).map (centeredPath h) =
          brownianBridgeLaw h 0 0 W := by
  intro W hW s t h y x
  apply ProbabilityMeasure.toMeasure_injective
  change ((W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y x)).map
      (centeredPath h) =
    (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h 0 0)
  rw [Measure.map_map (measurable_centeredPath h)
    (measurable_brownianBridgePath h y x)]
  apply Measure.map_congr
  filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
  exact centeredPath_brownianBridgePath h y x w hw

end PathLaws

end
