/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryFullInterval
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Candidate 32 full interval 413

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 full interval 413 c data used in the quadratic-form certificates. -/
def candidate32FullInterval413C : SplitBinaryQuartic :=
  ⟨0, -1, -1, -3, 5, -3, 13⟩
/-- The candidate 32 full interval 413 pairs data used in the quadratic-form certificates. -/
def candidate32FullInterval413Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (1, 2), (3, 1),
    (0, 2), (2, 2), (-1, 2), (3, 2), (4, 1), (-2, 2), (2, 3), (0, 3)]

theorem candidate32FullInterval413Initial {n : ℕ} (hn : n ≤ 22680) :
    Represents candidate32FullInterval413C.matrix.toQuadraticForm' n :=
  candidate32FullInterval413C.represents_of_full_shared_interval
    sharedBinaryWindowBasisR256Via512 candidate32FullInterval413Pairs 22681
    (by decide +kernel) (by omega)

end Freely290
