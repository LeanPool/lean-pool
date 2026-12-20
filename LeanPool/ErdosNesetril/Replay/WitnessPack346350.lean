/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders

/-! Assemble the checked relabeling witnesses required by a family of rows. -/

@[expose] public section
namespace EN.Certificate.WitnessPack346350

/-- Store a Boolean check with the construction that requires it. -/
structure Entry (α : Type) where
  /-- The Boolean condition that must hold to construct the stored value. -/
  test : Bool
  /-- Construct the value after verifying its stored Boolean condition. -/
  finish : test = true → α

/-- Store a Boolean condition together with the construction justified by its truth. -/
def defer {α : Type} {b : Bool} (f : b = true → α) : Entry α := ⟨b, f⟩

/-- Check every Boolean prerequisite in the stored witness entries. -/
def valid {α : Type} : List (Entry α) → Bool
  | [] => true
  | x :: xs => x.test && valid xs

/-- The proof for a batch supplies the original proof required by each entry.
    Every entry is used once and its position is preserved. -/
def collect {α : Type} : (xs : List (Entry α)) → valid xs = true → List α
  | [], _ => []
  | x :: xs, h =>
    let p : x.test = true ∧ valid xs = true := Bool.and_eq_true_iff.mp h
    x.finish p.1 :: collect xs p.2

/-- Extract the array of values from entries whose Boolean conditions have been verified. -/
def build {α : Type} (xs : List (Entry α)) (h : valid xs = true) : Array α :=
  (collect xs h).toArray

theorem count {α : Type} (xs : List (Entry α)) (h : valid xs = true) :
    (collect xs h).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect, List.length_cons, ih]

end EN.Certificate.WitnessPack346350
