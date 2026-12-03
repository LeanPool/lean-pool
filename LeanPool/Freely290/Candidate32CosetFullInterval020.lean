/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryWindowBasisR32
public import LeanPool.Freely290.SharedBinaryFullInterval

/-! # Candidate 32 coset full interval 020

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 coset full interval 020 c data used in the quadratic-form certificates. -/
def candidate32CosetFullInterval020C : SplitBinaryQuartic :=
  ⟨0, -3, -1, -5, 5, 10, 13⟩
/-- The candidate 32 coset full interval 020 pairs data used in the quadratic-form certificates.
-/
def candidate32CosetFullInterval020Pairs : List (ℤ × ℤ) :=
  [(0, 0), (-1, 1), (1, 0), (0, 1), (-2, 1), (-2, 2), (-1, 2), (2, 0), (-3, 2), (1, 1)]

theorem candidate32CosetFullInterval020Initial (n : ℕ) (hn : n < 533) :
    Represents candidate32CosetFullInterval020C.matrix.toQuadraticForm' n :=
  candidate32CosetFullInterval020C.represents_of_full_shared_interval
    sharedBinaryWindowBasisR32 candidate32CosetFullInterval020Pairs 533
    (by decide +kernel) hn

end Freely290
