/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Bridge endpoints -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.Provider

/-- The affine representation in `lem:BBest` has the stated endpoints almost surely
under a supplied Brownian coordinate law. -/
theorem brownianBridgeLaw_endpoints_ae :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ {s t : ℝ} (h : s < t) (y x : ℝ),
        ∀ᵐ w ∂(brownianBridgeLaw h y x W : Measure C(↥(Set.Icc s t), ℝ)),
          w ⟨s, le_rfl, h.le⟩ = y ∧ w ⟨t, h.le, le_rfl⟩ = x := by
  intro W hW s t h y x
  change ∀ᵐ w ∂(W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y x),
    w ⟨s, le_rfl, h.le⟩ = y ∧ w ⟨t, h.le, le_rfl⟩ = x
  have hs : MeasurableSet {w : C(↥(Set.Icc s t), ℝ) | w ⟨s, le_rfl, h.le⟩ = y} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have ht : MeasurableSet {w : C(↥(Set.Icc s t), ℝ) | w ⟨t, h.le, le_rfl⟩ = x} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  apply (ae_map_iff (measurable_brownianBridgePath h y x).aemeasurable (hs.inter ht)).2
  -- Transfer the deterministic endpoint identities along the affine map.
  filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
  exact ⟨brownianBridgePath_start h y x w hw, brownianBridgePath_end h y x w⟩

end PathLaws.Provider
