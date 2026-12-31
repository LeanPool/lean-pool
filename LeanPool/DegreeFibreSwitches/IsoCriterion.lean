/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCore

/-! # The two structural tests and the distance formula -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- Two odd closed trails in the original widths, with only the root shared
    and no support edge joining nonroot vertices on the two sides. -/
def SplitOdd (c : Caps n) (a : Fin n) (u v : List (Fin n)) : Prop :=
  u.length % 2 = 0 ∧ v.length % 2 = 0 ∧
  Fits c (walk a u a ++ walk a v a) ∧
  ∀ s ∈ u, s ≠ a → ∀ t ∈ v, t ≠ a → s ≠ t ∧ c (edge s t) = 0

/-- Every long simple even cycle has an odd-distance chord, and every
    one-root pair of odd closed trails has a crossing edge. -/
def Criteria (c : Caps n) : Prop :=
  (∀ a w, ¬ Hole c a w) ∧ (∀ a u v, ¬ SplitOdd c a u v)

/-- All degree fibres of this state space are connected. -/
def Connected (P : Graph n → Prop) : Prop :=
  ∀ X Y, P X → P Y → Same X Y → Reach P X Y

/-- Both shortest lengths equal half the full discrepancy minus the
    largest number of alternating closed trails. The unrestricted state
    space Clean has all the same labels and no multiplicity bounds. -/
def Isometric (P : Graph n → Prop) : Prop :=
  ∀ X Y, P X → P Y → Same X Y →
    ∃ p, Parts.IsP X Y p ∧ Dist P X Y (full X Y / 2 - p) ∧
      Dist Clean X Y (full X Y / 2 - p)

/-- Some c means finite residual width c. None means no upper bound. -/
abbrev Limits (n : Nat) := Edge n → Option Nat

/-- A mixed box uses the lower multiset even at unbounded coordinates. -/
def InMixed (L : Graph n) (C : Limits n) (X : Graph n) : Prop :=
  Clean X ∧ ∀ e, L.count e ≤ X.count e ∧
    ∀ k, C e = some k → X.count e ≤ L.count e + k

/-- Replace every infinite width by m, keeping the finite widths intact. -/
def cap (C : Limits n) (m : Nat) : Caps n := fun e => (C e).getD m

/-- Test all finite trails. Each has a finite common bound on the
    numbers of copies it uses at the unbounded pairs. A positive
    replacement bound keeps the support graph unchanged. -/
def MixedCriteria (C : Limits n) : Prop :=
  ∀ j, Criteria (cap C (j + 2))

end DegreeBox
