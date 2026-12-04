/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryFullInterval
public import LeanPool.Freely290.SharedBinaryWindowBasisR32

/-! # Candidate 32 full interval 352

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 full interval 352 c data used in the quadratic-form certificates. -/
def candidate32FullInterval352C : SplitBinaryQuartic :=
  ⟨0, -1, -1, -3, 5, -6, 13⟩
/-- The candidate 32 full interval 352 pairs data used in the quadratic-form certificates. -/
def candidate32FullInterval352Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (3, 1), (-2, 1)]

theorem candidate32FullInterval352Initial {n : ℕ} (hn : n ≤ 298) :
    Represents candidate32FullInterval352C.matrix.toQuadraticForm' n :=
  candidate32FullInterval352C.represents_of_full_shared_interval
    sharedBinaryWindowBasisR32 candidate32FullInterval352Pairs 299 (by decide +kernel)
    (by omega)

end Freely290
