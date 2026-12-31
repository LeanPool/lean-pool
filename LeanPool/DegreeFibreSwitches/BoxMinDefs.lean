/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-! # Minimal disconnected pairs and their alternating presentations -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- Smaller changes, including presentations leaving some common copies on both
    sides, cannot separate a fibre. -/
def Shorter (c : Caps n) (m : Nat) : Prop :=
  ∀ U R B : Graph n, Fits c (U ++ R) → Fits c (U ++ B) → Same R B →
    R.length + B.length < m → Reach (Fits c) (U ++ R) (U ++ B)

/-- Remove the common multiset from a minimum disconnected change. -/
structure Minimal (c : Caps n) (U R B : Graph n) : Prop where
  /-- The common copies together with the red copies fit the residual capacities. -/
  left : Fits c (U ++ R)
  /-- The common copies together with the blue copies fit the residual capacities. -/
  right : Fits c (U ++ B)
  /-- The red and blue copies give equal degrees at every vertex. -/
  same : Same R B
  /-- No edge remains in both colours after removal of the common copies. -/
  apart : Apart R B
  /-- No sequence of switches within the residual box joins the two states. -/
  bad : ¬ Reach (Fits c) (U ++ R) (U ++ B)
  /-- Every feasible change with equal degrees and fewer displayed copies is reachable. -/
  shorter : Shorter c (R.length + B.length)

/-- An even closed walk presenting both colours of a minimum change. -/
def Critical (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop :=
  w.length % 2 = 1 ∧
  ∃ U : Graph n, Minimal c U (evens (walk a w a)) (odds (walk a w a))

end DegreeBox
