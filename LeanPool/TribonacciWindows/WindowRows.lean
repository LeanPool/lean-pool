/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Checking window consistency in intervals

The smaller finite checks combine to yield consistency for every window.
-/

@[expose] public section
namespace Tribonacci

/-- A property holds at every index from the start through the specified number of entries. -/
abbrev Interval (P : Nat → Prop) (start size : Nat) := ∀ i : Fin size, P (start + i.val)

theorem intervalJoin {P : Nat → Prop} (start left right : Nat)
    (hl : Interval P start left) (hr : Interval P (start + left) right) :
    Interval P start (left + right) := by
  intro i
  by_cases hi : i.val < left
  · exact hl ⟨i.val, hi⟩
  · have h := hr ⟨i.val - left, by have := i.isLt; omega⟩
    simpa only [show start + left + (i.val - left) = start + i.val by omega] using h

theorem intervalAll {n : Nat} [NeZero n] {Q : Fin n → Prop}
    (h : Interval (fun i => Q (Fin.ofNat n i)) 0 n) : ∀ q, Q q := by
  intro q
  simpa using h q

/-- One window has the required output, first letters, projections and child windows. -/
abbrev RowOK {w n : Nat} (d : Windows w n) (k : Nat) (q : Fin w) :=
  (d.word q)[k]? = some (d.machine.output (d.project q)) ∧
  (∀ bit, nextLabel (d.first q) bit = (d.step q bit).map d.first) ∧
  (∀ bit, (d.step q bit).map d.project = d.machine.step (d.project q) bit) ∧
  (∀ bit, (d.step q bit).map d.word =
    (d.step q bit).map (fun _ => (d.children q bit).take (k + 1)))

private theorem subst_split (xs : List Letter) (hne : xs ≠ []) (b : Bool) :
    xs.flatMap subst = (if b then [Letter.a] else []) ++
      (xs.flatMap subst).drop (if b then 1 else 0) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest => cases b <;> cases x <;> rfl

theorem consistentOfRows {w n k : Nat} (d : Windows w n)
    (start : d.project d.start = d.machine.start)
    (first : d.first d.start = Letter.a)
    (initial : d.word d.start = (block d.depth Letter.a).take (k + 1))
    (rows : ∀ q, RowOK d k q) : Consistent d k where
  start := start
  first := first
  initial := initial
  output q := (rows q).1
  labels q := (rows q).2.1
  quotient q := (rows q).2.2.1
  windows q := (rows q).2.2.2
  split q b := by
    apply subst_split
    intro h
    have ho := (rows q).1
    simp [h] at ho

end Tribonacci
