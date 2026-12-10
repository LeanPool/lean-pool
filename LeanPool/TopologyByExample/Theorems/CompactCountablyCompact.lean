/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact factors and countable compactness

Proper maps lift cluster points, so their inverse images preserve countable
compactness. Applying this to the projections gives the compact-factor product
theorem without any separation hypothesis.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section
open Set Filter Topology
namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inverse image of a countably compact set under a proper map is countably compact. -/
theorem isCountablyCompact_preimage_of_isProperMap {s : Set Y} (hs : IsCountablyCompact s)
    {f : X → Y} (hf : IsProperMap f) : IsCountablyCompact (f ⁻¹' s) := by
  intro l _ _ hl
  have hmap : map f l ≤ 𝓟 s := by
    rwa [map_le_iff_le_comap, comap_principal]
  obtain ⟨y, hy, hyc⟩ := hs hmap
  obtain ⟨x, hxy, hx⟩ := hf.clusterPt_of_mapClusterPt hyc
  exact ⟨x, show f x ∈ s from hxy.symm ▸ hy, hx⟩

/-- The product of a compact space and a countably compact space is countably compact. -/
theorem countablyCompactSpace_prod_of_compact_left
    [CompactSpace X] [CountablyCompactSpace Y] : CountablyCompactSpace (X × Y) := by
  apply isCountablyCompact_univ_iff.mp
  simpa using isCountablyCompact_preimage_of_isProperMap
    (X := X × Y) (Y := Y) CountablyCompactSpace.isCountablyCompact_univ
    isProperMap_snd_of_compactSpace

/-- The product of a countably compact space and a compact space is countably compact. -/
theorem countablyCompactSpace_prod_of_compact_right
    [CountablyCompactSpace X] [CompactSpace Y] : CountablyCompactSpace (X × Y) := by
  apply isCountablyCompact_univ_iff.mp
  simpa using isCountablyCompact_preimage_of_isProperMap
    (X := X × Y) (Y := X) CountablyCompactSpace.isCountablyCompact_univ
    isProperMap_fst_of_compactSpace

end TopologyByExample
