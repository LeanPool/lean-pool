/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryFullInterval
public import LeanPool.Freely290.SharedBinaryWindowBasisR16

/-! # Candidate 32 full interval 282

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 full interval 282 c data used in the quadratic-form certificates. -/
def candidate32FullInterval282C : SplitBinaryQuartic :=
  ⟨0, -4, -1, -2, 5, -4, 13⟩
/-- The candidate 32 full interval 282 pairs data used in the quadratic-form certificates. -/
def candidate32FullInterval282Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (2, 1)]

theorem candidate32FullInterval282Initial {n : ℕ} (hn : n ≤ 68) :
    Represents candidate32FullInterval282C.matrix.toQuadraticForm' n :=
  candidate32FullInterval282C.represents_of_full_shared_interval
    sharedBinaryWindowBasisR16 candidate32FullInterval282Pairs 69 (by decide +kernel)
    (by omega)

end Freely290
