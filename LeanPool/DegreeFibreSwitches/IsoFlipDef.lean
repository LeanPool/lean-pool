/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCore

/-! # The two pairs inserted by a switch inside the shores of a cycle -/

@[expose] public section
namespace DegreeBox.Flip

variable {n : Nat}

/-- Exactly one endpoint of e is in S. -/
def Cross (S : List (Fin n)) (e : Edge n) : Prop :=
  (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

/-- All the listed edges have exactly one endpoint in S. -/
def Across (S : List (Fin n)) (G : Graph n) : Prop := ∀ e ∈ G, Cross S e

/-- A square takes X to Z while Y is fixed. Both inserted edges
    have even incidence with S. All untouched edges cross. -/
structure Internal (X Z Y : Graph n) : Prop where
  /-- The original red matching is loopless. -/
  clean : Clean X
  /-- The original and new red states have the same degrees. -/
  same : Same X Z
  /-- The original red state is disjoint from the target. -/
  old : Apart X Y
  /-- The new red state is disjoint from the target. -/
  next : Apart Z Y
  /-- The two replacements are the only noncrossing pairs. -/
  data : ∃ (S : List (Fin n)) (i j k l : Edge n) (U : Graph n),
    Z.Perm (i :: j :: U) ∧ X.Perm (k :: l :: U) ∧ ¬ Cross S i ∧ ¬ Cross S j ∧
    Across S U ∧ Across S Y

end DegreeBox.Flip
