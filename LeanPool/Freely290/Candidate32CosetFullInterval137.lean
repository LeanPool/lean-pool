/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryWindowBasisR64
public import LeanPool.Freely290.SharedBinaryFullInterval

/-! # Candidate 32 coset full interval 137

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 coset full interval 137 c data used in the quadratic-form certificates. -/
def candidate32CosetFullInterval137C : SplitBinaryQuartic :=
  ⟨0, -3, -1, -3, 5, 6, 13⟩
/-- The candidate 32 coset full interval 137 pairs data used in the quadratic-form certificates.
-/
def candidate32CosetFullInterval137Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (-1, 1), (-2, 1), (2, 0), (1, 1), (-1, 2), (-2, 2), (-3, 1),
    (0, 2), (2, 1)]

theorem candidate32CosetFullInterval137Initial (n : ℕ) (hn : n < 1183) :
    Represents candidate32CosetFullInterval137C.matrix.toQuadraticForm' n :=
  candidate32CosetFullInterval137C.represents_of_full_shared_interval
    sharedBinaryWindowBasisR64 candidate32CosetFullInterval137Pairs 1183
    (by decide +kernel) hn

end Freely290
