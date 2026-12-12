/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ScatteredDoubleGraph
public import LeanPool.TopologyByExample.Spaces.SolomonVariant

/-!
# A countably metacompact double with clopen-inseparable apexes

The two closed sheets retain the countable metacompactness of the space with repeated
isolated levels, while the obstruction to a clopen base separates neither tip from the other.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace
namespace TopologyByExample.SolomonVariantDouble

/-- The continuous displacement of the second sheet. -/
noncomputable def displacement : C(SolomonVariant.Space, ℝ) :=
  ⟨fun x ↦ max (SolomonVariant.coord x - 1 / 2) 0,
    (SolomonVariant.continuous_coord.sub continuous_const).max continuous_const⟩

/-- The union of the zero sheet and the displaced sheet. -/
abbrev Space := DoubleGraph.Space displacement

private theorem tip_nonzero : displacement SolomonVariant.tip ≠ 0 := by
  change max (SolomonVariant.coord SolomonVariant.tip - 1 / 2) 0 ≠ 0
  rw [SolomonVariant.coord_tip]
  norm_num

instance : Nontrivial Space :=
  ⟨⟨DoubleGraph.upper displacement SolomonVariant.tip,
    DoubleGraph.lower displacement SolomonVariant.tip,
    fun he ↦ tip_nonzero (congrArg (fun z : Space ↦ z.val.2) he)⟩⟩

theorem scatteredSpace : ScatteredSpace Space := by
  let := SolomonVariant.scatteredSpace
  infer_instance

theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let := SolomonVariant.countablyMetacompactSpace
  infer_instance

theorem not_totallySeparatedSpace : ¬TotallySeparatedSpace Space := by
  apply DoubleGraph.not_totallySeparatedSpace displacement tip_nonzero
  intro C hC ht hc
  apply SolomonVariant.not_clopen_tip_upper_half hC ht
  intro x hx
  by_contra hle
  exact hc hx (max_eq_right (sub_nonpos.mpr (not_lt.mp hle)))

end TopologyByExample.SolomonVariantDouble
