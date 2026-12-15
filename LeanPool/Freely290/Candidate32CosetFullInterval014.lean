/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryWindowBasisR32
public import LeanPool.Freely290.SharedBinaryFullInterval

/-! # Candidate 32 coset full interval 014

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 coset full interval 014 c data used in the quadratic-form certificates. -/
def candidate32CosetFullInterval014C : SplitBinaryQuartic :=
  ⟨0, -5, -1, -1, 5, 8, 13⟩
/-- The candidate 32 coset full interval 014 pairs data used in the quadratic-form certificates.
-/
def candidate32CosetFullInterval014Pairs : List (ℤ × ℤ) :=
  [(0, 0), (-1, 1), (1, 0), (0, 1), (-2, 1), (-2, 2), (-1, 2), (2, 0), (-3, 2), (0, 2)]

theorem candidate32CosetFullInterval014Initial (n : ℕ) (hn : n < 511) :
    Represents candidate32CosetFullInterval014C.matrix.toQuadraticForm' n :=
  candidate32CosetFullInterval014C.represents_of_full_shared_interval
    sharedBinaryWindowBasisR32 candidate32CosetFullInterval014Pairs 511
    (by decide +kernel) hn

end Freely290
