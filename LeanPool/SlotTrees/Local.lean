/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Cuts

/-!
# Localisation inside a slot tree

A subtree sees only its own slots R, but the matching J is global. The
first invariant compares long durations and late ends at every internal
cut. The second bounds how many jobs can start at any given set of local
coordinates. These two inequalities survive restriction to a subwindow.
-/
@[expose] public section

namespace SlotTree
noncomputable section

open scoped Classical in
/-- A job meets the duration threshold and is due by the specified deadline. -/
def available (l y : ℕ) (x : Slot) := l ≤ x.duration ∧ x.finish ≤ y
open scoped Classical in
/-- A sufficiently long job whose release precedes the specified window. -/
def before (m a : ℕ) (x : Slot) := m < x.duration ∧ x.start < a

open scoped Classical in
/-- The deadline and start-count bounds used inside a window of the slot tree. -/
structure View (t q : ℕ) (J R : Rows) (m a b : ℕ) : Prop where
  deadlines : ∀ l y, m < l → l ≤ b - a → a ≤ y → y ≤ b →
    count R (long l) < count R (late y) + t * (count J (available l y) + q)
  starts : ∀ p : ℕ → Prop, (∀ z, p z → a ≤ z ∧ z ≤ b) →
    count J (fun x => p x.start) ≤ count R (fun x => p x.start)

variable {t q H m a b c d M z n l : ℕ} {R S J E : Rows}

open scoped Classical in
/-- A postorder neighbour is either finished or has a long duration.
An ancestor can be long on either side of the window. -/
theorem View.restrict (V : View t q J R m a b)
    (sub : a ≤ c) (right : d ≤ b) (hm : m ≤ M)
    (split : ∀ p, count R p = count S p + count E p)
    (outside : ∀ x ∈ E, (x.start < c ∨ d < x.start) ∧
      (x.finish ≤ c ∨ d - c ≤ x.duration)) :
    View t q J S M c d := by
  constructor
  · intro l y hl hu hy hv
    have r := V.deadlines l y (by omega) (by omega) (by omega) (by omega)
    have h : count E (late y) ≤ count E (long l) := by
      apply count_le
      intro x hx h'
      have := (outside x hx).2
      unfold late at h'
      unfold long
      omega
    rw [split, split (late y)] at r
    omega
  · intro p hp
    have r := V.starts p fun i hi => ⟨sub.trans (hp i hi).1, (hp i hi).2.trans right⟩
    rw [split, count_zero (R := E) (p := fun x => p x.start) (by
      intro x hx hs
      have := (outside x hx).1
      have := hp _ hs
      omega)] at r
    simpa using r

open scoped Classical in
/-- Some cut in the window meets at least the given number of jobs finishing in it. -/
def peak (J : Rows) (n a b : ℕ) := ∃ y, a ≤ y ∧ y ≤ b ∧
  n ≤ count J (fun x => live y x ∧ x.finish ≤ b)

open scoped Classical in
/-- Descending into a window adds one *distinct* job. -/
theorem peak.step {x : Slot} (hx : x ∈ J)
    (ha : a ≤ x.start) (hb : x.finish ≤ b) (hc : x.start ≤ c)
    (hd : d < x.finish) (child : peak J n c d) : peak J (n + 1) a b := by
  obtain ⟨y, hy, hy', hk⟩ := child
  refine ⟨y, by omega, by omega, Nat.lt_of_le_of_lt hk ?_⟩
  apply count_strict hx
  · exact ⟨⟨by omega, by omega⟩, hb⟩
  · exact fun h => by have := h.2; omega
  · exact fun i _ hi => ⟨hi.1, hi.2.trans (by omega)⟩

open scoped Classical in
/-- Part B: enough surviving durations force one job entirely inside. -/
theorem View.localize (V : View t q J R m a b)
    (ab : a ≤ b) (lo : m < l) (hi : l ≤ b - a)
    (range : ∀ x ∈ R, x.finish ≤ b)
    (room : t * (z + q) ≤ count R (long l))
    (left : count J (before m a) ≤ z) :
    ∃ x ∈ J, a ≤ x.start ∧ l ≤ x.duration ∧ x.finish ≤ b := by
  by_contra! h
  have he : count R (late b) = 0 := count_zero fun x hx => Nat.not_lt.mpr (range x hx)
  have hu : count J (available l b) ≤ count J (before m a) := by
    apply count_le
    intro x hx hh
    exact ⟨lo.trans_le hh.1, lt_of_not_ge fun p =>
      (h x hx p hh.1).not_ge hh.2⟩
  have r := V.deadlines l b lo hi ab le_rfl
  rw [he, zero_add] at r
  exact r.not_ge ((Nat.mul_le_mul_left t (Nat.add_le_add_right (hu.trans left) q)).trans room)

open scoped Classical in
/-- Moving past one slot spends at most one start of its own plus H
crossings of the exit of its child. -/
theorem pass (width : d - c ≤ M) (mm : m ≤ M)
    (cap : count J (live d) ≤ H) (left : count J (before m a) ≤ z)
    (own : count J (fun x => a ≤ x.start ∧ x.start < b ∧
      (x.start < c ∨ d < x.start)) ≤ 1) :
    count J (before M b) ≤ z + (H + 1) := by
  let p := fun x : Slot => a ≤ x.start ∧ x.start < b ∧ (x.start < c ∨ d < x.start)
  have hv : count J (before M b) ≤ count J (before m a) +
      count J (fun x => live d x ∨ p x) := by
    apply split_le
    intro x hx h
    have := x.fits
    unfold before at *
    simp only [live, p]
    omega
  have hw : count J (fun x => live d x ∨ p x) ≤ count J (live d) + count J p :=
    split_le fun _ _ h => h
  change count J p ≤ 1 at own
  omega

end
end SlotTree
