/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Issue

/-! # Assets on hand -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

variable {M : Type*} [AddCommMonoid M] {x y z : M}

open scoped Classical in
/-- Given x, also have y on hand. -/
def Hand (x y : M) : Prop := x + y = x

open scoped Classical in
lemma Hand.eq (h : Hand x y) : x + y = x := h

open scoped Classical in
lemma hand_zero : Hand x 0 := add_zero _

open scoped Classical in
lemma Hand.add (h : Hand x y) (g : Hand x z) : Hand x (y + z) := by rw [Hand, ← add_assoc,h.eq,g.eq]

open scoped Classical in
lemma Hand.more (h : Hand x y) : Hand (x + z) y := by rw [Hand, add_right_comm,h.eq]

open scoped Classical in
lemma Hand.before (h : Hand x y) : Hand (z + x) y := by rw [add_comm]; exact h.more

open scoped Classical in
lemma Hand.trans (h : Hand x y) (g : Hand y z) : Hand x z := by
  rw [Hand,← h.eq,add_assoc,g.eq]

open scoped Classical in
lemma Hand.map (h : Hand x y) {N F : Type*} [AddCommMonoid N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) : Hand (f x) (f y) := by
  rw [Hand,← map_add,h.eq]

open scoped Classical in
lemma hand_sum {I : Type*} {s : Finset I} {f : I → M}
    (h : ∀ i ∈ s, Hand x (f i)) : Hand x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hand_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable [PartialOrder M] [IsOrderedAddMonoid M]

open scoped Classical in
lemma Hand.take (h : Hand x y) (g : z ≤ y) : x + z ≤ x :=
  (add_le_add le_rfl g).trans h.eq.le

open scoped Classical in
lemma Hand.pay (h : Hand x y) {c} (g : z ≤ y + c) : x + z ≤ x + c :=
  (add_le_add le_rfl g).trans (by rw [← add_assoc,h.eq])

open scoped Classical in
lemma Hand.free (h : Hand x y) (hz : 0 ≤ z) (g : z ≤ y) : Hand x z :=
  le_antisymm (h.take g) (le_add_of_nonneg_right hz)

open scoped Classical in
lemma Hand.use (h : Hand x y) (hz : 0 ≤ x) : y ≤ x := by
  nth_rw 1 [← h.eq]
  exact le_add_of_nonneg_left hz

variable {S K A : Type} [Field K] {P : Market S K} [CommSemiring A] [Algebra K A]

open scoped Classical in
lemma Stock.hand {x : Asset P A} (hx : Stock x) : Hand x x :=
  hx.free hx le_rfl

end OAI.NumberTheory.RankCircuits.Aero
