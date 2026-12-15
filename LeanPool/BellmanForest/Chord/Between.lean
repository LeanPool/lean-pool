/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Data.Fin.Tuple.Sort

public import LeanPool.BellmanForest.Chord.FreeChord

/-!
# A far support between the chord's ends forces a good order

Lemma 1 of the rotation argument (`docs/zone-lointaine.md`): if the support at
250° or at 290° comes strictly between the two chord ends in the order of the
six contacts, the order is good (`good_of_between`, checked by the kernel on
the 720 orders: 360 of them, exactly the good ones).

Times only give a weak order. Sorting the contacts by time, ties broken by a
priority that puts the far support between the ends, gives an order of the
contacts that the plan follows (`exists_good_order`).
-/

@[expose] public section


namespace BellmanForest.Chord

instance : DecidablePred GoodOrder := fun order => by unfold GoodOrder; infer_instance

/-- The contact comes strictly between the chord's two ends. -/
def Between (order : Equiv.Perm (Fin 6)) (contact : Fin 6) : Prop :=
  order.symm 0 < order.symm contact ∧ order.symm contact < order.symm 4 ∨
    order.symm 4 < order.symm contact ∧ order.symm contact < order.symm 0

instance (order : Equiv.Perm (Fin 6)) (contact : Fin 6) : Decidable (Between order contact) := by
  unfold Between; infer_instance

private def candidateOrders : List (List (Fin 6)) :=
  (freeWeightTable.flatMap fun entry => entry.orbit.map fun member => List.ofFn member.order) ++
    tightOrders.map List.ofFn

private theorem good_of_mem {order : Fin 6 → Fin 6}
    (member : List.ofFn order ∈ candidateOrders) : GoodOrder order := by
  simp only [candidateOrders, List.mem_append, List.mem_flatMap, List.mem_map] at member
  rcases member with ⟨entry, registered, image, imageMem, same⟩ | ⟨tight, tightMem, same⟩
  · exact Or.inl ⟨entry, registered, image, imageMem, List.ofFn_injective same⟩
  · exact Or.inr (List.ofFn_injective same ▸ tightMem)

private theorem computed_between :
    ∀ order : Equiv.Perm (Fin 6), Between order 2 ∨ Between order 3 →
      List.ofFn (order : Fin 6 → Fin 6) ∈ candidateOrders := by
  decide +kernel

theorem good_of_between :
    ∀ order : Equiv.Perm (Fin 6), Between order 2 ∨ Between order 3 → GoodOrder order :=
  fun order between => good_of_mem (computed_between order between)

/-- Tie-break: `first`, then `contact`, then `last`, then the others. -/
def priority (first contact last index : Fin 6) : ℕ :=
  if index = first then 0 else if index = contact then 1 else if index = last then 2 else 3

theorem position_lt {α : Type*} [LinearOrder α] {key : Fin 6 → α} {order : Equiv.Perm (Fin 6)}
    (sorted : Monotone (key ∘ order)) {early late : Fin 6} (before : key early < key late) :
    order.symm early < order.symm late := by
  by_contra! reversed
  have keys := sorted reversed
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at keys
  exact absurd before (not_lt.mpr keys)

theorem sorted_between {times : Fin 6 → ℝ} {first contact last : Fin 6}
    (firstContact : first ≠ contact) (contactLast : contact ≠ last) (firstLast : first ≠ last)
    (early : times first ≤ times contact) (late : times contact ≤ times last) :
    ∃ order : Equiv.Perm (Fin 6), Monotone (times ∘ order) ∧
      order.symm first < order.symm contact ∧ order.symm contact < order.symm last := by
  set key : Fin 6 → Lex (ℝ × ℕ) := fun index =>
    toLex (times index, priority first contact last index) with key_def
  have sorted := Tuple.monotone_sort key
  refine ⟨Tuple.sort key, fun below above ordered => ?_, position_lt sorted ?_,
    position_lt sorted ?_⟩
  · have keys := sorted ordered
    simp only [Function.comp_apply, key_def, Prod.Lex.toLex_le_toLex] at keys
    rcases keys with smaller | ⟨same, _⟩
    · exact smaller.le
    · exact same.le
  · simp only [key_def, Prod.Lex.toLex_lt_toLex, priority, firstContact.symm, ite_true,
      ite_false]
    rcases early.lt_or_eq with smaller | same
    · exact Or.inl smaller
    · exact Or.inr ⟨same, by norm_num⟩
  · simp only [key_def, Prod.Lex.toLex_lt_toLex, priority, firstContact.symm, contactLast.symm,
      firstLast.symm, ite_true, ite_false]
    rcases late.lt_or_eq with smaller | same
    · exact Or.inl smaller
    · exact Or.inr ⟨same, by norm_num⟩

/-- A far support met between the chord's ends, possibly at the same time as
one of them: some good order is followed by the plan. -/
theorem exists_good_order {times : Fin 6 → ℝ} {contact : Fin 6} (far : contact = 2 ∨ contact = 3)
    (between : times 0 ≤ times contact ∧ times contact ≤ times 4 ∨
      times 4 ≤ times contact ∧ times contact ≤ times 0) :
    ∃ order : Fin 6 → Fin 6, GoodOrder order ∧ Monotone (times ∘ order) := by
  have startContact : (0 : Fin 6) ≠ contact := by rcases far with rfl | rfl <;> decide
  have contactEnd : contact ≠ 4 := by rcases far with rfl | rfl <;> decide
  have startEnd : (0 : Fin 6) ≠ 4 := by decide
  have between' : ∃ order : Equiv.Perm (Fin 6), Monotone (times ∘ order) ∧
      Between order contact := by
    rcases between with ⟨early, late⟩ | ⟨early, late⟩
    · obtain ⟨order, sorted, first, second⟩ :=
        sorted_between startContact contactEnd startEnd early late
      exact ⟨order, sorted, Or.inl ⟨first, second⟩⟩
    · obtain ⟨order, sorted, first, second⟩ :=
        sorted_between contactEnd.symm startContact.symm startEnd.symm early late
      exact ⟨order, sorted, Or.inr ⟨first, second⟩⟩
  obtain ⟨order, sorted, inside⟩ := between'
  refine ⟨order, good_of_between order ?_, sorted⟩
  rcases far with rfl | rfl
  · exact Or.inl inside
  · exact Or.inr inside

end BellmanForest.Chord
