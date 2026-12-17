/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Slots, jobs and cuts

All coordinates are integral. We count a job on the cut immediately
after x iff start ≤ x < finish. In particular a job ending at x does
not contribute. A list counts occurrences, even for coincident labels.
-/

@[expose] public section

namespace SlotTree
open Finset
noncomputable section

open scoped Classical in
/-- A job with a release time, duration, and deadline that permits at least one placement. -/
structure Slot where
  /-- The earliest allowed start of the job. -/
  start : ℕ
  /-- The length of time the job occupies. -/
  duration : ℕ
  /-- The latest allowed completion time. -/
  finish : ℕ
  fits : start + duration ≤ finish

open scoped Classical in
/-- A job with just enough time between its release and deadline. -/
def slot (a l : ℕ) : Slot := ⟨a, l, a + l, le_rfl⟩

open scoped Classical in
/-- A list of jobs whose repeated entries count as distinct occurrences. -/
abbrev Rows := List Slot

open scoped Classical in
/-- The number of occurrences in a row satisfying the given predicate. -/
def count (R : Rows) (p : Slot → Prop) : ℕ :=
  (R.filter (fun x => decide (p x))).length

open scoped Classical in
@[simp] theorem count_nil (p : Slot → Prop) : count [] p = 0 := rfl
open scoped Classical in
@[simp] theorem count_cons (x : Slot) (R : Rows) (p : Slot → Prop) :
    count (x :: R) p = (if p x then 1 else 0) + count R p := by
  by_cases h : p x <;> simp [count, h, Nat.add_comm]

open scoped Classical in
@[simp] theorem count_append (R S : Rows) (p : Slot → Prop) :
    count (R ++ S) p = count R p + count S p := by simp [count]

variable {R S J : Rows} {p u v : Slot → Prop}

open scoped Classical in
theorem count_le (f : ∀ x ∈ R, p x → u x) : count R p ≤ count R u := by
  induction R with
  | nil => simp
  | cons x R ih =>
    simp only [count_cons]
    have := f x (by simp)
    exact Nat.add_le_add (by split_ifs <;> first | omega | tauto)
      (ih fun y hy => f y (by simp [hy]))

open scoped Classical in
theorem count_bound (R : Rows) (p : Slot → Prop) : count R p ≤ R.length :=
  List.length_filter_le _ _

open scoped Classical in
theorem count_all (f : ∀ x ∈ R, p x) : count R p = R.length := by
  unfold count
  rw [List.filter_eq_self.mpr fun x hx => by simpa using f x hx]

open scoped Classical in
theorem count_zero (f : ∀ x ∈ R, ¬p x) : count R p = 0 := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    simp [f x (by simp), ih (fun y hy => f y (by simp [hy]))]

open scoped Classical in
theorem split_le (f : ∀ x ∈ R, p x → u x ∨ v x) :
    count R p ≤ count R u + count R v := by
  induction R with
  | nil => simp
  | cons x R ih =>
    have := f x (by simp)
    have := ih fun y hy => f y (by simp [hy])
    simp only [count_cons]
    split_ifs <;> first | omega | tauto

open scoped Classical in
theorem count_strict {x : Slot} (hx : x ∈ R) (hu : u x) (hp : ¬p x)
    (f : ∀ y ∈ R, p y → u y) : count R p < count R u := by
  induction R with
  | nil => simp at hx
  | cons y R ih =>
    have h := fun z hz => f z (List.mem_cons_of_mem y hz)
    simp only [count_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := count_le h
      simp [hu, hp]
      omega
    · have := ih hx h
      have := f y (by simp)
      split_ifs <;> first | omega | tauto

open scoped Classical in
/-- A job contributes to the cut just after its start and before its finish. -/
def live (z : ℕ) (x : Slot) := x.start ≤ z ∧ z < x.finish
open scoped Classical in
/-- The job's duration is at least the given threshold. -/
def long (l : ℕ) (x : Slot) := l ≤ x.duration
open scoped Classical in
/-- The job's finish is strictly after the given cut. -/
def late (z : ℕ) (x : Slot) := z < x.finish
open scoped Classical in
/-- The job's start is at or before the given cut. -/
def early (z : ℕ) (x : Slot) := x.start ≤ z

open scoped Classical in
theorem sweep (R : Rows) (z : ℕ) :
    count R (early z) + count R (late z) = R.length + count R (live z) := by
  induction R with
  | nil => simp
  | cons x R ih =>
    have := x.fits
    simp only [count_cons, List.length_cons]
    by_cases h : x.start ≤ z <;> by_cases k : z < x.finish <;>
      simp [live, early, late, h, k] <;> omega

open scoped Classical in
theorem count_indices (R : Rows) (p : Slot → Prop) :
    count R p = #{i : Fin R.length | p (R.get i)} := by
  induction R with
  | nil => simp
  | cons x R ih =>
    rw [count_cons, ih, Finset.card_filter, Finset.card_filter]
    change _ = ∑ i : Fin (R.length + 1), if p ((x :: R).get i) then (1 : ℕ) else 0
    rw [Fin.sum_univ_succ]
    by_cases h : p x <;> simp [h]

end
end SlotTree
