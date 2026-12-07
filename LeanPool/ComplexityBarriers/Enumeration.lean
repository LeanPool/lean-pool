/-
Copyright (c) 2026 Chaos EMB. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chaos EMB
-/
module

public import Mathlib.Data.List.Nodup

/-!
# Fixed-length enumerations for Boolean tables, circuits, and oracle transcripts

The upstream MIT notice for the shared enumeration code is in
`LeanPool/ComplexityBarriers.lean`.
-/

@[expose] public section

namespace ComplexityBarriers.Enumeration

/-- Update coordinate `k` of a Boolean assignment `x` to `b`. -/
def setBit (x : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = k then b else x i

/-- All lists of the specified length drawn from `alphabet`, in alphabet order. -/
def allListsOfLen {α : Type*} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | length + 1 => alphabet.flatMap (fun a => (allListsOfLen alphabet length).map (a :: ·))

lemma allListsOfLen_length {α : Type*} (alphabet : List α) (length : Nat) :
    (allListsOfLen alphabet length).length = alphabet.length ^ length := by
  induction length with
  | zero => simp [allListsOfLen]
  | succ length ih =>
    simp only [allListsOfLen, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate_nat, Nat.pow_succ']

lemma mem_allListsOfLen_iff {α : Type*} {alphabet : List α} {length : Nat} {word : List α} :
    word ∈ allListsOfLen alphabet length ↔ word.length = length ∧ word ⊆ alphabet := by
  induction length generalizing word with
  | zero => cases word <;> simp [allListsOfLen]
  | succ length ih =>
    cases word with
    | nil => simp [allListsOfLen, List.mem_flatMap, List.mem_map]
    | cons a word =>
      simp [allListsOfLen, List.mem_flatMap, List.mem_map, ih, List.cons_subset, and_left_comm]

lemma mem_allListsOfLen {α : Type*} {alphabet : List α} {length : Nat} {word : List α}
    (hlen : word.length = length) (hmem : ∀ a ∈ word, a ∈ alphabet) :
    word ∈ allListsOfLen alphabet length :=
  mem_allListsOfLen_iff.2 ⟨hlen, hmem⟩

/-- All `2 ^ length` Boolean tables of the specified length. -/
abbrev allBoolTables : Nat → List (List Bool) := allListsOfLen [false, true]

lemma allBoolTables_length (length : Nat) : (allBoolTables length).length = 2 ^ length :=
  allListsOfLen_length [false, true] length

lemma allBoolTables_nodup (length : Nat) : (allBoolTables length).Nodup := by
  induction length with
  | zero => simp [allBoolTables, allListsOfLen]
  | succ length ih =>
    simp only [allBoolTables, allListsOfLen, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.Nodup.append (ih.map List.cons_injective) (ih.map List.cons_injective)
    intro word hfalse htrue
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hfalse
    obtain ⟨_, _, heq⟩ := List.mem_map.1 htrue
    simp at heq

lemma mem_allBoolTables_length {length : Nat} {table : List Bool}
    (hmem : table ∈ allBoolTables length) : table.length = length :=
  (mem_allListsOfLen_iff.1 hmem).1

lemma exists_mem_not_mem_of_nodup_lt {α : Type*} {source target : List α}
    (hdistinct : source.Nodup) (hlt : target.length < source.length) :
    ∃ x ∈ source, x ∉ target := by
  classical
  by_contra hmissing
  apply Nat.not_le_of_lt hlt
  apply hdistinct.length_le_of_subset
  intro x hx
  by_contra hmem
  exact hmissing ⟨x, hx, hmem⟩

end ComplexityBarriers.Enumeration
