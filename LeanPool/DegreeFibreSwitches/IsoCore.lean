/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxDistanceDef

/-! # Counting switches and maximizing the number of alternating trails -/

@[expose] public section
namespace DegreeBox

/-- Length counts square switches. Reordering the list of copies costs zero. -/
inductive Path {n : Nat} (P : Graph n → Prop) : Graph n → Graph n → Nat → Prop where
  /-- Reordering edge copies between admissible states costs zero switches. -/
  | perm {X Y} : P X → P Y → X.Perm Y → Path P X Y 0
  /-- A square switch with both endpoints in `P` gives a path of length one. -/
  | step {X Y} : P X → P Y → Switch X Y → Path P X Y 1
  /-- Concatenating paths through a common state adds their switch counts. -/
  | trans {X Y Z} {i j} : Path P X Y i → Path P Y Z j → Path P X Z (i + j)

/-- There is a path of this length and all paths have at least this length. -/
def Dist {n : Nat} (P : Graph n → Prop) (X Y : Graph n) (m : Nat) : Prop :=
  Path P X Y m ∧ ∀ j, Path P X Y j → m ≤ j

end DegreeBox

namespace DegreeBox.Parts

variable {n : Nat}

/-- Coordinatewise residual copies of each colour, after full cancellation. -/
def Residue (X Y R B : Graph n) : Prop :=
  ∀ e : Edge n, R.count e = X.count e - Y.count e ∧
    B.count e = Y.count e - X.count e

/-- A nonempty alternating closed walk in the residual copies, starting in red. -/
def Trail (R B : Graph n) : Prop :=
  ∃ (a : Fin n) (w : List (Fin n)),
    w.length % 2 = 1 ∧ Clean (walk a w a) ∧ Apart R B ∧
    R = evens (walk a w a) ∧ B = odds (walk a w a)

/-- Partition each list of copies by permutations into k paired parts of type Q. -/
def Pieces (Q : Graph n → Graph n → Prop) : Nat → Graph n → Graph n → Prop
  | 0, R, B => R = [] ∧ B = []
  | k + 1, R, B => ∃ A D S T : Graph n, R.Perm (A ++ S) ∧ B.Perm (D ++ T) ∧
      Q A D ∧ Pieces Q k S T

/-- The maximum must be attained. -/
def Top (P : Nat → Prop) (p : Nat) : Prop :=
  P p ∧ ∀ q, P q → q ≤ p

/-- The two residual lists have a common decomposition into k paired parts. -/
def Attains (Q : Graph n → Graph n → Prop) (X Y : Graph n) (k : Nat) : Prop :=
  ∃ R B, Residue X Y R B ∧ Pieces Q k R B

/-- The greatest number of alternating closed trails in a partition of the discrepancy. -/
def IsP (X Y : Graph n) (p : Nat) : Prop :=
  Top (Attains Trail X Y) p

end DegreeBox.Parts
