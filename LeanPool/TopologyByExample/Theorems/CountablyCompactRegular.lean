/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Separation.Regular

/-!
# First countable, countably compact Hausdorff spaces are regular

Let `x` be a point with a countable neighbourhood base `u 0 ⊇ u 1 ⊇ ⋯` and let `K` be a countably
compact set such that `x` can be separated by disjoint neighbourhoods from
every point of `K` (for instance, in a Hausdorff space). Then `x` and `K` have disjoint
neighbourhoods. Indeed, otherwise every closure `closure (u n)` meets `K`, say at `y n`; the
sequence `y` has a cluster point `z ∈ K`; if `V ∋ x` and `W ∋ z` are disjoint neighbourhoods, with
`W` open, and `u m ⊆ V`, then `closure (u m)` misses `W`, so `y n ∉ W` for all `n ≥ m`,
contradicting that `z` is a cluster point of `y`.

Applied to closed sets, which are countably compact in a countably compact space, this shows that
a first countable, countably compact Hausdorff space is regular.

Nothing beyond the separation of `x` from the points of `K` is used: the argument assumes no
regularity, and Hausdorffness only through the hypothesis that `x` and each point of `K` have
disjoint neighbourhoods. First countability is needed only at `x`.

## Main statements

* `IsCountablyCompact.disjoint_nhdsSet_nhds_of_forall_disjoint`: the general separation of a point
  with countably generated neighbourhood filter from a countably compact set.
* `IsCountablyCompact.disjoint_nhdsSet_nhds`: the same in a Hausdorff space.
* `TopologyByExample.regularSpace_of_firstCountableTopology_of_countablyCompactSpace`: a first
  countable, countably compact Hausdorff space is regular.

## Tags

countably compact, first countable, regular, Hausdorff

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Let `x` have a countably generated neighbourhood filter and let `K` be a countably compact set
such that `x` and each point of `K` have disjoint neighbourhoods (so, in particular, `x ∉ K`).
Then `x` and `K` have disjoint neighbourhoods. -/
theorem IsCountablyCompact.disjoint_nhdsSet_nhds_of_forall_disjoint {K : Set X}
    (hK : IsCountablyCompact K) {x : X} [(𝓝 x).IsCountablyGenerated]
    (h : ∀ y ∈ K, Disjoint (𝓝 x) (𝓝 y)) : Disjoint (𝓝ˢ K) (𝓝 x) := by
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  by_contra hd
  -- Every `closure (u n)` meets `K`.
  have hmeet : ∀ n, (closure (u n) ∩ K).Nonempty := by
    intro n
    rw [← not_disjoint_iff_nonempty_inter]
    intro he
    have hK' : (closure (u n))ᶜ ∈ 𝓝ˢ K :=
      isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun y hy hyc ↦ he.ne_of_mem hyc hy rfl
    exact hd (disjoint_of_disjoint_of_mem
      (disjoint_compl_left.mono_right subset_closure) hK' (hu.mem n))
  choose y hy using hmeet
  obtain ⟨z, hzK, hz⟩ := hK.seq_clusterPt y (Eventually.of_forall fun n ↦ (hy n).2)
  have hxz : Disjoint (𝓝 x) (𝓝 z) := h z hzK
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.disjoint_iff.1 hxz
  obtain ⟨m, hm⟩ := hu.toHasBasis.mem_iff.1 hV
  -- `closure (u m)` misses the open neighbourhood `interior W` of `z`.
  have hcl : Disjoint (closure (u m)) (interior W) :=
    ((hVW.mono_left (hm.2)).mono_right interior_subset).closure_left isOpen_interior
  obtain ⟨n, hnW, hmn⟩ :=
    ((hz.frequently (interior_mem_nhds.2 hW)).and_eventually (eventually_ge_atTop m)).exists
  exact hcl.ne_of_mem (closure_mono (hu.antitone hmn) (hy n).1) hnW rfl

/-- In a Hausdorff space, a point `x` with a countably generated neighbourhood filter and a
countably compact set `K` not containing it have disjoint neighbourhoods. -/
theorem IsCountablyCompact.disjoint_nhdsSet_nhds [T2Space X] {K : Set X}
    (hK : IsCountablyCompact K) {x : X} [(𝓝 x).IsCountablyGenerated] (hx : x ∉ K) :
    Disjoint (𝓝ˢ K) (𝓝 x) :=
  hK.disjoint_nhdsSet_nhds_of_forall_disjoint fun _ hy ↦
    disjoint_nhds_nhds.2 fun h ↦ hx (h ▸ hy)

namespace TopologyByExample

/-- A first countable, countably compact Hausdorff space is regular. -/
theorem regularSpace_of_firstCountableTopology_of_countablyCompactSpace [FirstCountableTopology X]
    [CountablyCompactSpace X] [T2Space X] : RegularSpace X :=
  ⟨fun hs hx ↦ hs.isCountablyCompact.disjoint_nhdsSet_nhds hx⟩

end TopologyByExample
