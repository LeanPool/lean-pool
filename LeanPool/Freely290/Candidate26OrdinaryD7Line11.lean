/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD7Core

/-! # Candidate 26 ordinary d7 line 11

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinaryD7Local11 :
    ∀ x y z : Fin 7,
      splitPrimeNorm (residueVector ![x, y, z]) % 7 ∈ ([0, 3, 5, 6] : List ℤ) →
        ∃ k,
          residueDivisibilityCheck (candidate26OrdinaryD7Frames 11 k) 7
              (residueVector ![x, y, z]) =
            true :=
  by decide +kernel

end Freely290
