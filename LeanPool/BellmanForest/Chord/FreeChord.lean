/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.FreeWeightTable
public import LeanPool.BellmanForest.Chord.Symmetry

/-!
# The chord theorem with free weights

A chord of a plan and its four other supports, met in a good order, force
length `2` on a plan that escapes. Good orders: the `328` images, under the
eight symmetries of `Entry.orbit`, of the `42` entries of `freeWeightTable`,
each with rational weights checked by the kernel, and the `32` of
`tightOrders`, which are `chord_bound`'s up to swapping the chord's ends and
reversing the plan. These `360` are the orders with the support at 250° or
290° between the chord's ends, all the rotation argument needs; `72` more
orders have weights too (`--all-orders` in the generator), the `288` others
have none.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- The six contacts of a chord of the plan `γ` turned by `frame`, met at
`times`, in any order. -/
structure ChordContacts (γ : ℝ → ℂ) (frame : ℂ) (length : ℝ) (times : Fin 6 → ℝ) : Prop where
  unit : ‖frame‖ = 1
  within : ∀ index, times index ∈ Set.Icc 0 length
  supports : ∀ index, ∀ other ∈ Set.Icc 0 length,
    pair (directions index) (frame * γ other) ≤ pair (directions index) (frame * γ (times index))

/-- `order position` is the contact met at that position. -/
def GoodOrder (order : Fin 6 → Fin 6) : Prop :=
  (∃ entry ∈ freeWeightTable, ∃ image ∈ entry.orbit, image.order = order) ∨ order ∈ tightOrders

variable {γ : ℝ → ℂ} {frame : ℂ} {length : ℝ} {times : Fin 6 → ℝ}

theorem directions_swap (index : Fin 6) : directions (Equiv.swap 0 4 index) = directions index := by
  fin_cases index <;> rfl

/-- Both chord ends lie on the chord: they may trade places. -/
theorem ChordContacts.swapEnds (contacts : ChordContacts γ frame length times) :
    ChordContacts γ frame length (times ∘ Equiv.swap 0 4) := by
  refine ⟨contacts.unit, fun index => contacts.within _, fun index other inside => ?_⟩
  have support := contacts.supports (Equiv.swap 0 4 index) other inside
  rwa [directions_swap] at support

theorem ChordContacts.bound_of_admissible (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    (escapes : Escapes γ length) (contacts : ChordContacts γ frame length times)
    (order : Admissible times ∨ Admissible fun index => -times index) : 2 ≤ length :=
  chord_bound lipschitz origin escapes ⟨contacts.unit, contacts.within, contacts.supports, order⟩

/-- Chord theorem with free weights: a plan that escapes and meets the six
contacts of one of its chords in a good order has length at least `2`. -/
theorem good_chord_bound (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    (escapes : Escapes γ length) (contacts : ChordContacts γ frame length times)
    {order : Fin 6 → Fin 6} (good : GoodOrder order) (ordered : Monotone (times ∘ order)) :
    2 ≤ length := by
  rcases good with ⟨entry, member, image, imageMember, rfl⟩ | member
  · have valid := entry.valid_of_check (List.all_eq_true.mp freeWeightTable_checked entry member)
    exact (valid.orbit imageMember).bound lipschitz origin escapes contacts.unit contacts.within
      contacts.supports ordered
  have swapped := contacts.swapEnds
  simp only [tightOrders, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals
    have step0 := ordered (show (0 : Fin 6) ≤ 1 by decide)
    have step1 := ordered (show (1 : Fin 6) ≤ 2 by decide)
    have step2 := ordered (show (2 : Fin 6) ≤ 3 by decide)
    have step3 := ordered (show (3 : Fin 6) ≤ 4 by decide)
    have step4 := ordered (show (4 : Fin 6) ≤ 5 by decide)
    simp only [Function.comp_apply, Matrix.cons_val, Fin.isValue] at step0 step1 step2 step3 step4
    first
    | (refine contacts.bound_of_admissible lipschitz origin escapes (Or.inl ?_)
       simp only [Admissible, max_le_iff, le_min_iff]
       refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    | (refine contacts.bound_of_admissible lipschitz origin escapes (Or.inr ?_)
       simp only [Admissible, max_le_iff, le_min_iff, neg_le_neg_iff]
       refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    | (refine swapped.bound_of_admissible lipschitz origin escapes (Or.inl ?_)
       simp only [Admissible, max_le_iff, le_min_iff, Function.comp_apply, Equiv.swap_apply_def]
       simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
       refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    | (refine swapped.bound_of_admissible lipschitz origin escapes (Or.inr ?_)
       simp only [Admissible, max_le_iff, le_min_iff, neg_le_neg_iff, Function.comp_apply,
         Equiv.swap_apply_def]
       simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
       refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

end BellmanForest.Chord
