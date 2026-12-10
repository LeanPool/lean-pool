/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Closure of size `κ` under finitary operations

Let `κ` be an infinite cardinal. A set of size at most `κ` can be enlarged to a set of size at
most `κ` that is closed under at most `κ` operations, each of which assigns a set of size at most
`κ` to every finite set. The closed set is the union of an increasing sequence: each round adds
the values of all operations on all finite subsets of the previous round.

Such closures replace the elementary submodels of size `κ` used in set-theoretic topology. In
Z. Balogh, *Nonshrinking open covers and K. Morita's duality conjectures*, Topology Appl. 115
(2001) 333–341, the argument passes to an elementary submodel of size `κ`; each use of
elementarity there amounts to closure under one explicitly chosen operation, so it suffices to
close a set of size `κ` under the operations needed.

The structure follows the countable version
`TopologyByExample.ScreenableDowker.exists_countable_closed`
(`TopologyByExample.OpenProblems.Solutions.TbeOp0381.Closure`), adapted here to an arbitrary
infinite cardinal.

## Main results

* `TopologyByExample.Morita.Balogh.exists_kappa_closed`: closure under finitary operations.
* `TopologyByExample.Morita.Balogh.exists_kappa_closed_unary`: closure under unary operations.
* `TopologyByExample.Morita.Balogh.exists_kappa_closed_binary`: closure under binary operations.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Cardinal

namespace TopologyByExample.Morita.Balogh

universe u

variable {α ι : Type u}

/-- A union of at most `κ` sets, each of size at most `κ`, has size at most `κ`. -/
theorem mk_iUnion_le_of_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {β : Type u} (f : β → Set α)
    (hβ : #β ≤ κ) (hf : ∀ b, #(f b) ≤ κ) : #(⋃ b, f b) ≤ κ :=
  (mk_iUnion_le f).trans <|
    (mul_le_mul' hβ (ciSup_le' hf)).trans (mul_eq_self hκ).le

/-- The finite subsets of a set of size at most `κ` are at most `κ` in number. -/
theorem mk_finset_subset_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {M : Set α} (hM : #M ≤ κ) :
    #{F : Finset α // (F : Set α) ⊆ M} ≤ κ := by
  classical
  have hinj : Function.Injective
      fun F : {F : Finset α // (F : Set α) ⊆ M} ↦ F.val.subtype (· ∈ M) := by
    intro F G h
    apply Subtype.ext
    rw [← Finset.subtype_map_of_mem (p := (· ∈ M)) fun x hx ↦ F.property hx,
      ← Finset.subtype_map_of_mem (p := (· ∈ M)) fun x hx ↦ G.property hx]
    exact congrArg (Finset.map (Function.Embedding.subtype _)) h
  have hsurj : Function.Surjective fun l : List M ↦ l.toFinset := fun s ↦
    ⟨s.toList, Finset.toList_toFinset s⟩
  calc #{F : Finset α // (F : Set α) ⊆ M} ≤ #(Finset M) := mk_le_of_injective hinj
    _ ≤ #(List M) := mk_le_of_surjective hsurj
    _ ≤ max ℵ₀ #M := mk_list_le_max _
    _ ≤ κ := max_le hκ hM

/-- One round of closure: add the values of all operations on finite subsets. -/
def kappaStep (op : ι → Finset α → Set α) (M : Set α) : Set α :=
  M ∪ ⋃ (p : ι × {F : Finset α // (F : Set α) ⊆ M}), op p.1 p.2.val

/-- The iterated rounds of closure. -/
def kappaIter (op : ι → Finset α → Set α) (S : Set α) : ℕ → Set α
  | 0 => S
  | k + 1 => kappaStep op (kappaIter op S k)

theorem kappaIter_mono (op : ι → Finset α → Set α) (S : Set α) :
    Monotone (kappaIter op S) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

theorem mk_kappaIter_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (op : ι → Finset α → Set α)
    (hι : #ι ≤ κ) (hop : ∀ i F, #(op i F) ≤ κ) {S : Set α} (hS : #S ≤ κ) (k : ℕ) :
    #(kappaIter op S k) ≤ κ := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    refine (mk_union_le _ _).trans (add_le_of_le hκ ih ?_)
    refine mk_iUnion_le_of_le hκ _ ?_ fun p ↦ hop p.1 p.2.val
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' hι (mk_finset_subset_le hκ ih)).trans (mul_eq_self hκ).le

/-- **Closure of size `κ`.** For an infinite cardinal `κ`, a set `S` of size at most `κ` lies in
a set `M` of size at most `κ` that is closed under each of at most `κ` operations assigning a
set of size at most `κ` to every finite set. -/
theorem exists_kappa_closed {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (op : ι → Finset α → Set α)
    (hι : #ι ≤ κ) (hop : ∀ i F, #(op i F) ≤ κ) {S : Set α} (hS : #S ≤ κ) :
    ∃ M : Set α, S ⊆ M ∧ #M ≤ κ ∧ ∀ i (F : Finset α), (F : Set α) ⊆ M → op i F ⊆ M := by
  classical
  refine ⟨⋃ k, kappaIter op S k, subset_iUnion (kappaIter op S) 0, ?_, fun i F hF ↦ ?_⟩
  · rw [← (Equiv.ulift.{u} (α := ℕ)).surjective.iUnion_comp]
    exact mk_iUnion_le_of_le hκ _ (mk_le_aleph0.trans hκ) fun k ↦
      mk_kappaIter_le hκ op hι hop hS _
  have hk : ∃ k, (F : Set α) ⊆ kappaIter op S k := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a F _ ih =>
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hF (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
      obtain ⟨k, hk⟩ := ih fun x hx ↦ hF (by simp [hx])
      refine ⟨max j k, fun x hx ↦ ?_⟩
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact kappaIter_mono op S (le_max_left j k) hj
      · exact kappaIter_mono op S (le_max_right j k) (hk hx)
  obtain ⟨k, hk⟩ := hk
  intro x hx
  exact mem_iUnion.2 ⟨k + 1, Or.inr (mem_iUnion.2 ⟨(i, ⟨F, hk⟩), hx⟩)⟩

/-- Closure of size `κ` under at most `κ` unary operations, each with values of size at most
`κ`. -/
theorem exists_kappa_closed_unary {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (op : ι → α → Set α)
    (hι : #ι ≤ κ) (hop : ∀ i a, #(op i a) ≤ κ) {S : Set α} (hS : #S ≤ κ) :
    ∃ M : Set α, S ⊆ M ∧ #M ≤ κ ∧ ∀ i, ∀ a ∈ M, op i a ⊆ M := by
  classical
  let op' : ι → Finset α → Set α := fun i F ↦ ⋃ a : F, op i a
  have hop' : ∀ i F, #(op' i F) ≤ κ := fun i F ↦
    mk_iUnion_le_of_le hκ _ ((lt_aleph0_of_finite _).le.trans hκ) fun a ↦ hop i a
  obtain ⟨M, hSM, hM, hcl⟩ := exists_kappa_closed hκ op' hι hop' hS
  refine ⟨M, hSM, hM, fun i a ha x hx ↦ hcl i {a} (by simpa using ha) ?_⟩
  exact mem_iUnion.2 ⟨⟨a, Finset.mem_singleton_self a⟩, hx⟩

/-- Closure of size `κ` under at most `κ` binary operations, each with values of size at most
`κ`. -/
theorem exists_kappa_closed_binary {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (op : ι → α → α → Set α)
    (hι : #ι ≤ κ) (hop : ∀ i a b, #(op i a b) ≤ κ) {S : Set α} (hS : #S ≤ κ) :
    ∃ M : Set α, S ⊆ M ∧ #M ≤ κ ∧ ∀ i, ∀ a ∈ M, ∀ b ∈ M, op i a b ⊆ M := by
  classical
  let op' : ι → Finset α → Set α := fun i F ↦ ⋃ p : F × F, op i p.1 p.2
  have hop' : ∀ i F, #(op' i F) ≤ κ := fun i F ↦
    mk_iUnion_le_of_le hκ _ ((lt_aleph0_of_finite _).le.trans hκ) fun p ↦ hop i _ _
  obtain ⟨M, hSM, hM, hcl⟩ := exists_kappa_closed hκ op' hι hop' hS
  refine ⟨M, hSM, hM, fun i a ha b hb x hx ↦ hcl i {a, b} ?_ ?_⟩
  · simp [insert_subset_iff, ha, hb]
  · exact mem_iUnion.2 ⟨(⟨a, by simp⟩, ⟨b, by simp⟩), hx⟩

end TopologyByExample.Morita.Balogh
