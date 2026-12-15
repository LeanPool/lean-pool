/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import Mathlib.Order.PiLex
public import Mathlib.Data.Int.Order.Basic

/-!
# A pure combinatorial binary Souslin-tree input

Nodes are binary sequences of countable ordinal length. The two letters are
represented by -1 and 1, and each sequence is extended by zero after its length.
Initial segments and both immediate successors belong to the tree. Normality
extends any node to every higher countable level. Every antichain is countable.
No topology or topological property occurs in this input.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.SuslinLine

/-- Initial-segment extension of coded nodes. -/
def IsPrefix {N : Set (Lex (OmegaOne → ℤ))} (height : N → OmegaOne) (s t : N) : Prop :=
  height s ≤ height t ∧ ∀ a < height s, s.val a = t.val a

/-- A normal binary Souslin tree, specified entirely in terms of sequences and order. -/
structure BinarySouslinTree where
  /-- The family of padded binary sequences. -/
  nodes : Set (Lex (OmegaOne → ℤ))
  /-- At least one node exists. -/
  nonempty : nodes.Nonempty
  /-- The countable ordinal length of a node. -/
  height : nodes → OmegaOne
  /-- Letters before the length are binary. -/
  binary : ∀ t a, a < height t → t.val a = -1 ∨ t.val a = 1
  /-- The padding after the length is zero. -/
  zero : ∀ t a, height t ≤ a → t.val a = 0
  /-- Initial segments belong to the tree. -/
  initial : ∀ t a, a ≤ height t → ∃ s, height s = a ∧ IsPrefix height s t
  /-- Every node has both binary immediate successors. -/
  split : ∀ t (e : ℤ), (e = -1 ∨ e = 1) →
    ∃ s, height s = Order.succ (height t) ∧ IsPrefix height t s ∧ s.val (height t) = e
  /-- Every node extends to every higher countable level. -/
  normal : ∀ t a, height t ≤ a → ∃ s, height s = a ∧ IsPrefix height t s
  /-- All families of pairwise incompatible nodes are countable. -/
  antichains : ∀ A : Set nodes,
    (∀ s ∈ A, ∀ t ∈ A, s ≠ t → ¬IsPrefix height s t) → A.Countable

namespace BinarySouslinTree
variable (T : BinarySouslinTree)

/-- Nodes ordered lexicographically, with the terminating zero between the binary letters. -/
abbrev Node := T.nodes

instance : Nonempty T.Node := T.nonempty.to_subtype

/-- Initial-segment extension within the tree. -/
abbrev Prefix : T.Node → T.Node → Prop := IsPrefix T.height

theorem prefix_refl (t : T.Node) : T.Prefix t t := ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem prefix_trans {s t u : T.Node} (hst : T.Prefix s t) (htu : T.Prefix t u) :
    T.Prefix s u := ⟨hst.1.trans htu.1,
  fun a ha ↦ (hst.2 a ha).trans (htu.2 a (ha.trans_le hst.1))⟩

theorem nonzero {t : T.Node} {a : OmegaOne} (ha : a < T.height t) : t.val a ≠ 0 := by
  rcases T.binary t a ha with h | h <;> simp [h]

/-- The negative immediate successor. -/
def left (t : T.Node) : T.Node := (T.split t (-1) (Or.inl rfl)).choose

/-- The positive immediate successor. -/
def right (t : T.Node) : T.Node := (T.split t 1 (Or.inr rfl)).choose

theorem prefix_left (t : T.Node) : T.Prefix t (T.left t) :=
  (T.split t (-1) (Or.inl rfl)).choose_spec.2.1

theorem prefix_right (t : T.Node) : T.Prefix t (T.right t) :=
  (T.split t 1 (Or.inr rfl)).choose_spec.2.1

theorem left_value (t : T.Node) : (T.left t).val (T.height t) = -1 :=
  (T.split t (-1) (Or.inl rfl)).choose_spec.2.2

theorem right_value (t : T.Node) : (T.right t).val (T.height t) = 1 :=
  (T.split t 1 (Or.inr rfl)).choose_spec.2.2

theorem height_left (t : T.Node) : T.height (T.left t) = Order.succ (T.height t) :=
  (T.split t (-1) (Or.inl rfl)).choose_spec.1

theorem height_right (t : T.Node) : T.height (T.right t) = Order.succ (T.height t) :=
  (T.split t 1 (Or.inr rfl)).choose_spec.1

/-- Every extension of the negative child is lexicographically below its parent. -/
theorem lt_of_prefix_left {t u : T.Node} (hu : T.Prefix (T.left t) u) : u < t := by
  refine ⟨T.height t, fun a ha ↦ ?_, ?_⟩
  · exact ((T.prefix_trans (T.prefix_left t) hu).2 a ha).symm
  · have hh : T.height t < T.height (T.left t) := by rw [height_left]; exact Order.lt_succ _
    rw [← hu.2 _ hh, T.left_value, T.zero t _ le_rfl]
    norm_num

/-- Every extension of the positive child is lexicographically above its parent. -/
theorem lt_of_prefix_right {t u : T.Node} (hu : T.Prefix (T.right t) u) : t < u := by
  refine ⟨T.height t, fun a ha ↦ ?_, ?_⟩
  · exact (T.prefix_trans (T.prefix_right t) hu).2 a ha
  · have hh : T.height t < T.height (T.right t) := by rw [height_right]; exact Order.lt_succ _
    rw [← hu.2 _ hh, T.right_value, T.zero t _ le_rfl]
    norm_num

theorem left_lt (t : T.Node) : T.left t < t := T.lt_of_prefix_left (T.prefix_refl _)

theorem lt_right (t : T.Node) : t < T.right t := T.lt_of_prefix_right (T.prefix_refl _)

instance : NoMinOrder T.Node := ⟨fun t ↦ ⟨T.left t, T.left_lt t⟩⟩
instance : NoMaxOrder T.Node := ⟨fun t ↦ ⟨T.right t, T.lt_right t⟩⟩
instance : Nontrivial T.Node :=
  ⟨⟨Classical.arbitrary T.Node, T.right (Classical.arbitrary T.Node), (T.lt_right _).ne⟩⟩

/-- Every lexicographic interval contains all extensions of one node. -/
theorem exists_prefix_cone_subset {s t : T.Node} (hst : s < t) :
    ∃ r : T.Node, ∀ u, T.Prefix r u → s < u ∧ u < t := by
  obtain ⟨a, he, ha⟩ := hst
  by_cases has : a < T.height s
  · refine ⟨T.right s, fun u hu ↦ ⟨T.lt_of_prefix_right hu, ?_⟩⟩
    have hsu := T.prefix_trans (T.prefix_right s) hu
    refine ⟨a, fun b hb ↦ (hsu.2 b (hb.trans has)).symm.trans (he b hb), ?_⟩
    rwa [← hsu.2 a has]
  · have haz : s.val a = 0 := T.zero s a (le_of_not_gt has)
    have hat : a < T.height t := by
      by_contra hn
      have htz := T.zero t a (le_of_not_gt hn)
      simp [haz, htz] at ha
    refine ⟨T.left t, fun u hu ↦ ⟨?_, T.lt_of_prefix_left hu⟩⟩
    have htu := T.prefix_trans (T.prefix_left t) hu
    refine ⟨a, fun b hb ↦ (he b hb).trans (htu.2 b (hb.trans hat)), ?_⟩
    rwa [← htu.2 a hat]

instance : DenselyOrdered T.Node := ⟨fun _ _ h ↦ by
  obtain ⟨r, hr⟩ := T.exists_prefix_cone_subset h
  exact ⟨r, hr r (T.prefix_refl r)⟩⟩

end BinarySouslinTree

/-- Existence of a normal binary Souslin tree, with no topological assumptions. -/
def ExistsBinarySouslinTree : Prop := Nonempty BinarySouslinTree

end TopologyByExample.SuslinLine
