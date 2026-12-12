/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenDispersionTreeCore
public import Mathlib.Topology.LocallyFinite

/-!
# The locally finite seed cover of the dispersion tree

Every noncore point has a neighbourhood in one seed, and every core point
has a neighbourhood meeting only the two incident seeds. This supplies
the local finiteness needed for depth-supported clopen diagonalization.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample.ClopenDispersionTree

open MetricAmalgam

/-- Each seed copy is closed. -/
theorem isClosed_range_ofSeed (s : Node) : IsClosed (range (ofSeed s)) :=
  (isometry_ofSeed s).isUniformInducing.isComplete_range.isClosed

/-- The seed copies cover the tree. -/
theorem iUnion_range_ofSeed : ⋃ s, range (ofSeed s) = (univ : Set Tree) := by
  ext x
  simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  exact exists_ofSeed x

/-- A core node is at unit distance from every nonincident seed. -/
theorem dist_node_ofSeed_of_notMem (k s : Node) (x : Seed) (hk : k ∉ labels s) :
    dist (node k) (ofSeed s x) = 1 := by
  rw [node, core_eq_ofPiece port isometry_port s]
  change dist (ofPiece port isometry_port s (port s ⟨k⟩))
    (ofPiece port isometry_port s (UnitSum.inl x)) = 1
  rw [(isometry_ofPiece port isometry_port s).dist_eq]
  rw [port, Padding.port_notMem (labels s) (localPort s) k hk, dist_comm,
    UnitSum.dist_inl_inr]

/-- A node occurs only in its own seed and its parent seed. -/
theorem label_incident (k s : Node) (h : k ∈ labels s) : s ∈ ({k, k.tail} : Set Node) := by
  rcases h with h | ⟨n, hn⟩
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using congrArg List.tail hn)

/-- The original seed copies form a locally finite closed cover. -/
theorem locallyFinite_ofSeed : LocallyFinite (fun s ↦ range (ofSeed s)) := by
  intro x
  by_cases hx : x ∈ range (core port isometry_port)
  · obtain ⟨⟨k⟩, rfl⟩ := hx
    refine ⟨ball (node k) 1, ball_mem_nhds _ zero_lt_one, ?_⟩
    apply (toFinite ({k, k.tail} : Set Node)).subset
    rintro s ⟨y, ⟨a, rfl⟩, hy⟩
    apply label_incident k s
    by_contra h
    have hd := dist_node_ofSeed_of_notMem k s a h
    have hh := mem_ball'.mp hy
    linarith
  · obtain ⟨s, a, rfl⟩ := exists_ofSeed x
    let U := range (ofPiece port isometry_port s) \ range (core port isometry_port)
    have hU : IsOpen U := isOpen_bulk port isometry_port s
    refine ⟨U, hU.mem_nhds ⟨mem_range_self (UnitSum.inl a), hx⟩, ?_⟩
    apply (finite_singleton s).subset
    rintro t ⟨y, ⟨b, rfl⟩, ⟨⟨z, hz⟩, hyn⟩⟩
    by_contra hts
    exact hyn (ofPiece_eq_of_ne_mem_core port isometry_port hts hz.symm)

/-- A nonempty clopen in the tree reaches a child of any seed it meets. -/
theorem clopen_meets_child {U : Set Tree} (hU : IsClopen U) {s : Node}
    (hne : ((ofSeed s) ⁻¹' U).Nonempty) : ∃ n, node (n :: s) ∈ U := by
  let e := ClopenTransversalSeed.normalizedHomeomorph
  have hC : IsClopen ((ofSeed s ∘ e.symm) ⁻¹' U) :=
    hU.preimage ((isometry_ofSeed s).continuous.comp e.symm.continuous)
  have hn : ((ofSeed s ∘ e.symm) ⁻¹' U).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨e a, by simpa using ha⟩
  obtain ⟨n, h⟩ := ClopenTransversalSeed.clopen_meets_childPorts hC hn
  refine ⟨n, ?_⟩
  rw [node_cons]
  exact h

/-- Nonempty clopens meet seed copies at arbitrarily large depths. -/
theorem clopen_meets_deep_piece {U : Set Tree} (hU : IsClopen U) (hne : U.Nonempty) (n : ℕ) :
    ∃ s, n ≤ s.length ∧ ((ofSeed s) ⁻¹' U).Nonempty := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨s, a, rfl⟩ := exists_ofSeed x
    exact ⟨s, Nat.zero_le _, a, hx⟩
  | succ n ih =>
    obtain ⟨s, hs, hne⟩ := ih
    obtain ⟨k, hk⟩ := clopen_meets_child hU hne
    refine ⟨k :: s, by simpa using Nat.succ_le_succ hs, seedRoot, ?_⟩
    change ofSeed (k :: s) seedRoot ∈ U
    rwa [← node_eq_ofSeed_root]

end TopologyByExample.ClopenDispersionTree
