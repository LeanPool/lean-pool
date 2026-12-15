/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Connected.Clopen

/-!
# Connected intersections of nested compact sets

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.CompactLimits

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

/-- A decreasing intersection of closed compact preconnected sets is preconnected. -/
theorem isPreconnected_iInter (K : ℕ → Set X) (hmono : Antitone K)
    (hcompact : ∀ n, IsCompact (K n)) (hclosed : ∀ n, IsClosed (K n))
    (hconnected : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iInter hclosed)).mpr
  intro A B hA hB hcover hdisjoint
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hdisjoint
  have hKU : (⋂ n, K n) ⊆ U ∪ V := hcover.trans (union_subset_union hAU hBV)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hmono.directed_ge hcompact
    hclosed ((hU.union hV).mem_nhdsSet.mpr hKU)
  have hsides : K n ⊆ U ∨ K n ⊆ V :=
    isPreconnected_iff_subset_of_disjoint.mp (hconnected n) U V hU hV hn
      (by rw [hUV.inter_eq, inter_empty])
  rcases hsides with hside | hside
  · left
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact hxA
    · exact (hUV.notMem_of_mem_left (hside (mem_iInter.mp hx n)) (hBV hxB)).elim
  · right
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact (hUV.notMem_of_mem_left (hAU hxA) (hside (mem_iInter.mp hx n))).elim
    · exact hxB

/-- A decreasing sequence of nonempty closed compact connected sets has connected intersection. -/
theorem isConnected_iInter (K : ℕ → Set X) (hmono : Antitone K)
    (hcompact : ∀ n, IsCompact (K n)) (hclosed : ∀ n, IsClosed (K n))
    (hconnected : ∀ n, IsConnected (K n)) : IsConnected (⋂ n, K n) :=
  ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    hmono.directed_ge (fun n ↦ (hconnected n).nonempty) hcompact hclosed,
   isPreconnected_iInter K hmono hcompact hclosed (fun n ↦ (hconnected n).isPreconnected)⟩

end TopologyByExample.CompactLimits
