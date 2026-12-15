/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenDispersionTreePorts

/-!
# The punctured dispersion tree has no countable clopen algebra pi-base

Nonempty clopens reach arbitrarily deep copies. A Cantor clopen patch away
from the root extends by retraction, producing clopens supported beyond any
fixed depth. A locally finite diagonal defeats every countable proposed
refinement family.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample.ClopenDispersionTree

open Conj5ThinSeed Conj5CantorCenters

/-- The Cantor coordinate seen from one piece. -/
def coreProjection (s : Node) (x : Tree) : Horizontal :=
  ClopenTransversalSeed.projection (ClopenTransversalSeed.normalizedHomeomorph (retract s x))

/-- Each piece-coordinate map is continuous. -/
theorem continuous_coreProjection (s : Node) : Continuous (coreProjection s) :=
  ClopenTransversalSeed.continuous_projection.comp
    (ClopenTransversalSeed.normalizedHomeomorph.continuous.comp (lipschitz_retract s).continuous)

/-- The target piece has its original Cantor coordinate. -/
theorem coreProjection_ofSeed_self (s : Node) (x : Seed) : coreProjection s (ofSeed s x) =
    ClopenTransversalSeed.projection (ClopenTransversalSeed.normalizedHomeomorph x) := by
  simp only [coreProjection, retract_ofSeed_self]

/-- A shallower piece has the root coordinate under a deeper retraction. -/
theorem coreProjection_ofSeed_shallow (s t : Node) (x : Seed) (h : t.length < s.length) :
    coreProjection s (ofSeed t x) =
      ClopenTransversalSeed.projection ClopenTransversalSeed.root := by
  have hne : t ≠ s := fun he ↦ (Nat.lt_irrefl _) (he ▸ h)
  simp [coreProjection, retract_ofSeed, pieceRetraction, hne, coreRetraction,
    route_eq_none_of_length_le s t h.le, seedPort, seedRoot]

/-- A node surviving the port deletion. -/
def puncturedNode (s : Node) : PuncturedTree := ⟨node s, node_notMem_collapseSet s⟩

/-- A child node is represented by the corresponding surviving child port. -/
theorem puncturedNode_cons (s : Node) (n : ℕ) : puncturedNode (n :: s) =
    puncturedOfSeed s (ClopenTransversalSeed.puncturedThinInclusion
      (ClopenTransversalSeed.data.boundaryPort n)) := by
  apply Subtype.ext
  exact node_cons s n

/-- A surviving root in its own seed. -/
def puncturedSeedRoot : ClopenTransversalSeed.Punctured :=
  ClopenTransversalSeed.puncturedSectionMap (ClopenTransversalSeed.data.coordinate (1, 0))

/-- The root of a punctured copy is its node. -/
theorem puncturedNode_eq_root (s : Node) :
    puncturedNode s = puncturedOfSeed s puncturedSeedRoot := by
  apply Subtype.ext
  exact node_eq_ofSeed_root s

/-- A nonempty clopen restriction meets a child node in the punctured tree. -/
theorem punctured_clopen_meets_child {U : Set PuncturedTree} (hU : IsClopen U) {s : Node}
    (hne : ((puncturedOfSeed s) ⁻¹' U).Nonempty) : ∃ n, puncturedNode (n :: s) ∈ U := by
  obtain ⟨n, hn⟩ := ClopenTransversalSeed.punctured_clopen_meets_childPorts
    (hU.preimage (continuous_puncturedOfSeed s)) hne
  exact ⟨n, by rw [puncturedNode_cons]; exact hn⟩

/-- Nonempty punctured-tree clopens meet pieces at arbitrary depth. -/
theorem punctured_clopen_meets_deep_piece {U : Set PuncturedTree} (hU : IsClopen U)
    (hne : U.Nonempty) (n : ℕ) :
    ∃ s, n ≤ s.length ∧ ((puncturedOfSeed s) ⁻¹' U).Nonempty := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨s, a, rfl⟩ := exists_puncturedOfSeed x
    exact ⟨s, Nat.zero_le _, a, hx⟩
  | succ n ih =>
    obtain ⟨s, hs, hne⟩ := ih
    obtain ⟨k, hk⟩ := punctured_clopen_meets_child hU hne
    refine ⟨k :: s, by simpa using Nat.succ_le_succ hs, puncturedSeedRoot, ?_⟩
    change puncturedOfSeed (k :: s) puncturedSeedRoot ∈ U
    rwa [← puncturedNode_eq_root]

/-- A clopen patch inside a given punctured-tree clopen can avoid any fixed depth. -/
theorem exists_deep_punctured_clopen {U : Set PuncturedTree} (hU : IsClopen U)
    (hne : U.Nonempty) (n : ℕ) :
    ∃ W : Set PuncturedTree, IsClopen W ∧ W.Nonempty ∧ W ⊆ U ∧
      ∀ t, t.length ≤ n → Disjoint W (range (puncturedOfSeed t)) := by
  obtain ⟨s, hs, hUs⟩ := punctured_clopen_meets_deep_piece hU hne (n + 1)
  obtain ⟨k, hk⟩ := punctured_clopen_meets_child hU hUs
  have : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : TotallyDisconnectedSpace Horizontal :=
    totallyDisconnectedSpace_subtype_iff.mpr BernsteinMeagreReservoir.totallyDisconnected_cantorSet
  obtain ⟨V, hV, hc, hr⟩ := exists_isClopen_of_totally_separated
    (ClopenTransversalSeed.projection_root_ne_childPort k).symm
  let g : PuncturedTree → Horizontal := fun x ↦ coreProjection s x.val
  refine ⟨U ∩ g ⁻¹' V,
    hU.inter (hV.preimage ((continuous_coreProjection s).comp continuous_subtype_val)),
      ⟨puncturedNode (k :: s), hk, ?_⟩, inter_subset_left, ?_⟩
  · change coreProjection s (node (k :: s)) ∈ V
    rw [node_cons, coreProjection_ofSeed_self]
    simpa only [seedChild, Homeomorph.apply_symm_apply] using hc
  · intro t ht
    apply disjoint_left.mpr
    rintro x ⟨_, hx⟩ ⟨y, rfl⟩
    apply hr
    change coreProjection s (ofSeed t
      (ClopenTransversalSeed.normalizedHomeomorph.symm y.val)) ∈ V at hx
    rwa [coreProjection_ofSeed_shallow s t _ (by omega)] at hx

/-- A clopen patch in the full tree can also avoid any prescribed depth. -/
theorem exists_deep_clopen {U : Set Tree} (hU : IsClopen U) (hne : U.Nonempty) (n : ℕ) :
    ∃ W : Set Tree, IsClopen W ∧ W.Nonempty ∧ W ⊆ U ∧
      ∀ t, t.length ≤ n → Disjoint W (range (ofSeed t)) := by
  obtain ⟨s, hs, hUs⟩ := clopen_meets_deep_piece hU hne (n + 1)
  obtain ⟨k, hk⟩ := clopen_meets_child hU hUs
  have : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : TotallyDisconnectedSpace Horizontal :=
    totallyDisconnectedSpace_subtype_iff.mpr BernsteinMeagreReservoir.totallyDisconnected_cantorSet
  obtain ⟨V, hV, hc, hr⟩ := exists_isClopen_of_totally_separated
    (ClopenTransversalSeed.projection_root_ne_childPort k).symm
  refine ⟨U ∩ coreProjection s ⁻¹' V,
    hU.inter (hV.preimage (continuous_coreProjection s)),
      ⟨node (k :: s), hk, ?_⟩, inter_subset_left, ?_⟩
  · change coreProjection s (node (k :: s)) ∈ V
    rw [node_cons, coreProjection_ofSeed_self]
    simpa only [seedChild, Homeomorph.apply_symm_apply] using hc
  · intro t ht
    apply disjoint_left.mpr
    rintro x ⟨_, hx⟩ ⟨y, rfl⟩
    apply hr
    change coreProjection s (ofSeed t y) ∈ V at hx
    rwa [coreProjection_ofSeed_shallow s t _ (by omega)] at hx

/-- A locally finite depth cover supports the diagonal against countable clopen refinements. -/
theorem no_countable_clopen_pi_base_of_depth {X : Type*} [TopologicalSpace X]
    (P : Node → Set X) (hP : LocallyFinite P) (hcover : ⋃ s, P s = univ)
    (a : X) (ha : a ∈ P [])
    (hpatch : ∀ U : Set X, IsClopen U → U.Nonempty → ∀ n : ℕ,
      ∃ W : Set X, IsClopen W ∧ W.Nonempty ∧ W ⊆ U ∧
        ∀ t, t.length ≤ n → Disjoint W (P t))
    (H : ℕ → Set X) (hH : ∀ n, IsClopen (H n)) (hne : ∀ n, (H n).Nonempty) :
    ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ ∀ n, ¬H n ⊆ U := by
  choose W hW hnW hsub hdepth using fun n ↦ hpatch (H n) (hH n) (hne n) n
  have hloc : LocallyFinite W := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hP x
    obtain ⟨N, hN⟩ := (hfin.image List.length).bddAbove
    refine ⟨V, hV, (finite_Iic N).subset ?_⟩
    rintro n ⟨y, hy, hyV⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y)
    have htN : t.length ≤ N := hN ⟨t, ⟨y, ht, hyV⟩, rfl⟩
    have hnt : n < t.length := by
      by_contra h
      exact (hdepth n t (by omega)).notMem_of_mem_left hy ht
    exact Nat.le_trans hnt.le htN
  have haW : a ∉ ⋃ n, W n := by
    intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact (hdepth n [] (Nat.zero_le n)).notMem_of_mem_left hn ha
  refine ⟨(⋃ n, W n)ᶜ,
    (show IsClopen (⋃ n, W n) from
      ⟨hloc.isClosed_iUnion (fun n ↦ (hW n).1), isOpen_iUnion (fun n ↦ (hW n).2)⟩).compl,
    ⟨a, haW⟩, ?_⟩
  intro n hHU
  obtain ⟨x, hx⟩ := hnW n
  exact hHU (hsub n hx) (mem_iUnion.mpr ⟨n, hx⟩)

/-- The actual punctured tree has no countable clopen algebra pi-base. -/
theorem punctured_no_countable_clopen_pi_base (H : ℕ → Set PuncturedTree)
    (hH : ∀ n, IsClopen (H n)) (hne : ∀ n, (H n).Nonempty) :
    ∃ U : Set PuncturedTree, IsClopen U ∧ U.Nonempty ∧ ∀ n, ¬H n ⊆ U :=
  no_countable_clopen_pi_base_of_depth (fun s ↦ range (puncturedOfSeed s))
    locallyFinite_puncturedOfSeed iUnion_range_puncturedOfSeed (puncturedNode [])
    ⟨puncturedSeedRoot, (puncturedNode_eq_root []).symm⟩
    (fun _ ↦ exists_deep_punctured_clopen) H hH hne

/-- The actual full tree has no countable clopen algebra pi-base. -/
theorem no_countable_clopen_pi_base (H : ℕ → Set Tree)
    (hH : ∀ n, IsClopen (H n)) (hne : ∀ n, (H n).Nonempty) :
    ∃ U : Set Tree, IsClopen U ∧ U.Nonempty ∧ ∀ n, ¬H n ⊆ U :=
  no_countable_clopen_pi_base_of_depth (fun s ↦ range (ofSeed s))
    locallyFinite_ofSeed iUnion_range_ofSeed (node [])
    ⟨seedRoot, (node_eq_ofSeed_root []).symm⟩
    (fun _ ↦ exists_deep_clopen) H hH hne

end TopologyByExample.ClopenDispersionTree
