/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonScattered
public import LeanPool.TopologyByExample.Theorems.ScatteredDoubleGraph

/-!
# A double of Solomon's scattered space

The union of the zero graph and the graph of the positive part of the height above the
midpoint consists of two closed copies of Solomon's space. A clopen separation of the two
apexes would pull back to a clopen apex neighbourhood confined to the upper half.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace
open TopologyByExample.SolomonSystem.Space

namespace TopologyByExample.ScatteredDoubleSolomon

/-- The two graphs meet exactly at levels at most one half. -/
noncomputable def rise (x : SolomonScattered) : ℝ := max (height x - 1 / 2) 0

/-- The vertical displacement is continuous. -/
theorem continuous_rise : Continuous rise :=
  (continuous_height.sub continuous_const).max continuous_const

/-- The displacement as a continuous map. -/
noncomputable def displacement : C(SolomonScattered, ℝ) := ⟨rise, continuous_rise⟩

/-- The two-sheeted space as a subspace of a Tychonoff product. -/
abbrev Space := DoubleGraph.Space displacement

instance : Nontrivial Space :=
  ⟨⟨DoubleGraph.upper _ apex, DoubleGraph.lower _ apex, fun he ↦ by
    have h := congrArg (fun z : Space ↦ z.val.2) he
    change max (1 - 1 / 2 : ℝ) 0 = 0 at h
    norm_num at h⟩⟩

/-- The two apexes cannot be separated by a clopen partition. -/
theorem not_totallySeparatedSpace : ¬ TotallySeparatedSpace Space := by
  apply DoubleGraph.not_totallySeparatedSpace _ (p := apex)
  · change max (1 - 1 / 2 : ℝ) 0 ≠ 0
    norm_num
  · intro U hU hp hsub
    apply Solomon.not_clopen_apex_upper_half hU hp
    intro x hx
    by_contra hle
    exact hsub hx (max_eq_right (sub_nonpos.mpr (not_lt.mp hle)))

/-- The closed zero sheet witnesses failure of normality. -/
theorem not_normalSpace : ¬ NormalSpace Space := fun _ ↦
  SolomonScattered.not_normalSpace
    (DoubleGraph.isClosedEmbedding_lower displacement).normalSpace

/-- The closed zero sheet witnesses failure of countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace Space := fun _ ↦
  SolomonScattered.not_countablyMetacompactSpace
    (DoubleGraph.isClosedEmbedding_lower displacement).countablyMetacompactSpace

end TopologyByExample.ScatteredDoubleSolomon
