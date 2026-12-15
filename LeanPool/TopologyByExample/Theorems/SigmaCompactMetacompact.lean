/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Metacompactness from a countable closed compact cover

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- A countable cover by closed compact sets yields point-finite open refinements. -/
theorem metacompactSpace_of_closed_compact_cover {X : Type*} [TopologicalSpace X]
    (K : ℕ → Set X) (hKc : ∀ n, IsCompact (K n)) (hKclosed : ∀ n, IsClosed (K n))
    (hK : ⋃ n, K n = univ) : MetacompactSpace X := by
  classical
  refine ⟨fun U hUo hU ↦ ?_⟩
  have hc (n : ℕ) : ∃ c : Set (Set X), c ⊆ U ∧ c.Finite ∧ K n ⊆ ⋃₀ c := by
    obtain ⟨c, hcU, hcf, hcover⟩ := (hKc n).elim_finite_subcover_image (c := id) hUo
      (by simpa only [id, ← sUnion_eq_biUnion, hU] using (subset_univ (K n)))
    exact ⟨c, hcU, hcf, by simpa only [id, ← sUnion_eq_biUnion] using hcover⟩
  choose c hcU hcf hcK using hc
  let earlier (n : ℕ) : Set X := ⋃ i ∈ Finset.range n, K i
  have hclosed (n : ℕ) : IsClosed (earlier n) :=
    isClosed_biUnion_finset fun i _ ↦ hKclosed i
  let layer (n : ℕ) : Set (Set X) := (fun u ↦ u \ earlier n) '' c n
  have hlf (n : ℕ) : (layer n).Finite := (hcf n).image _
  let V : Set (Set X) := ⋃ n, layer n
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp hv
    exact (hUo u (hcU n hu)).sdiff (hclosed n)
  · apply eq_univ_of_forall
    intro x
    have hex : ∃ n, x ∈ K n := iUnion_eq_univ_iff.mp hK x
    let n := Nat.find hex
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (hcK n (Nat.find_spec hex))
    refine mem_sUnion.mpr ⟨u \ earlier n, mem_iUnion.mpr ⟨n, u, hu, rfl⟩, hxu, ?_⟩
    intro hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact Nat.find_min hex (Finset.mem_range.mp hi) hxi
  · intro x
    obtain ⟨N, hxN⟩ := iUnion_eq_univ_iff.mp hK x
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((finite_Iic N).biUnion fun n _ ↦ hlf n).subset
    rintro v ⟨⟨w, hw⟩, hxw, rfl⟩
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp hw
    have hn : n ≤ N := by
      by_contra hn
      exact hxw.2 (mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr (lt_of_not_ge hn), hxN⟩)
    exact mem_iUnion₂.mpr ⟨n, hn, u, hu, rfl⟩
  · intro v hv
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp hv
    exact ⟨u, hcU n hu, sdiff_subset⟩

/-- A Hausdorff sigma-compact space is metacompact. -/
theorem metacompactSpace_of_sigmaCompactSpace_of_t2Space {X : Type*} [TopologicalSpace X]
    [SigmaCompactSpace X] [T2Space X] : MetacompactSpace X :=
  metacompactSpace_of_closed_compact_cover (compactCovering X) (isCompact_compactCovering X)
    (fun n ↦ (isCompact_compactCovering X n).isClosed) (iUnion_compactCovering X)

end TopologyByExample
