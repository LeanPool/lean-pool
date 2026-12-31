/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-! # Discrepancy in the original coordinates -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- Full sum of absolute differences. Only strictly increasing pairs can
    contribute when both lists have canonical, loopless entries. -/
def full (X Y : Graph n) : Nat :=
  ((List.finRange n).map (fun a => ((List.finRange n).map (fun b =>
    X.count (a,b) - Y.count (a,b) + (Y.count (a,b) - X.count (a,b)))).sum)).sum

/-- A disconnected pair in some degree fibre of the original box. -/
def Disconnected (L : Graph n) (c : Caps n) (k : Nat) : Prop :=
  ∃ X Y, InBox L c X ∧ InBox L c Y ∧ Same X Y ∧
    ¬ Reach (InBox L c) X Y ∧ full X Y ≤ k

end DegreeBox
