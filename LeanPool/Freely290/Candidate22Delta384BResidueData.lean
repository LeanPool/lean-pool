/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta384BDefinitions
public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 22 delta 384 bresidue data

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The candidate 22 delta 384 b good data used in the quadratic-form certificates. -/
def candidate22Delta384BGood (w : Fin 8) (n : ℤ) : Bool :=
  decide ((w.val, n % 8) ∈ ([(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (1, 7)] : List (ℕ × ℤ)))

theorem candidate22Delta384BGood_periodic (w : Fin 8) (n : ℤ) :
    candidate22Delta384BGood w (n % 8) = candidate22Delta384BGood w n := by
  simp only [candidate22Delta384BGood, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 384 b. -/
def candidate22Delta384BRows : Fin 8 → Fin 8 :=
  ![0, 0, 0, 0, 0, 0, 0, 1]

theorem candidate22Delta384BRows_checked :
    rationalThreeSquaresTailRowCheck 6 6 candidate22Delta384BRows
      candidate22Delta384BGood = true := by
  decide +kernel

end Freely290
