/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryFullInterval
public import LeanPool.Freely290.SharedBinaryWindowBasisR8

/-! # Candidate 32 full interval 243

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 full interval 243 c data used in the quadratic-form certificates. -/
def candidate32FullInterval243C : SplitBinaryQuartic :=
  ⟨0, 0, -1, -5, 5, -7, 13⟩
/-- The candidate 32 full interval 243 pairs data used in the quadratic-form certificates. -/
def candidate32FullInterval243Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1)]

theorem candidate32FullInterval243Initial {n : ℕ} (hn : n ≤ 58) :
    Represents candidate32FullInterval243C.matrix.toQuadraticForm' n :=
  candidate32FullInterval243C.represents_of_full_shared_interval sharedBinaryWindowBasisR8
    candidate32FullInterval243Pairs 59 (by decide +kernel) (by omega)

end Freely290
