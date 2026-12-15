/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD3Core

/-! # Candidate 26 ordinary d3 line 15

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinaryD3Local15 :
    ∀ x y z : Fin 3,
      splitPrimeNorm (residueVector ![x, y, z]) % 3 ∈ ([0, 1] : List ℤ) →
        ∃ k,
          residueDivisibilityCheck (candidate26OrdinaryD3Frames 15 k) 3
              (residueVector ![x, y, z]) =
            true :=
  by decide +kernel

end Freely290
