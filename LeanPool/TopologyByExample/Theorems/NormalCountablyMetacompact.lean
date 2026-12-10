/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactDecreasing
public import LeanPool.TopologyByExample.Theorems.Dowker

/-!
# Countable metacompactness in normal spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology
namespace TopologyByExample

/-- A normal countably metacompact space is countably paracompact. -/
theorem countablyParacompactSpace_of_normal_countablyMetacompact
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [CountablyMetacompactSpace X] :
    CountablyParacompactSpace X := by
  apply countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty
  intro F hFc hFa hF
  obtain ⟨H, hHo, hFH, hH⟩ :=
    exists_open_supersets_of_countablyMetacompactSpace F hFc hFa hF
  choose G hGo hFG hGH using fun n ↦ normal_exists_closure_subset (hFc n) (hHo n) (hFH n)
  exact ⟨G, hGo, hFG, subset_empty_iff.mp (hH ▸ iInter_mono hGH)⟩

end TopologyByExample
