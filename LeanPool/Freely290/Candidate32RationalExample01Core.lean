/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 32 rational example 01 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 32 rational example 01 computation. -/
def candidate32RationalExample01Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 2, -1, -7], ![0, 0, 5, -2], ![0, 0, 0, 13]]

/-- The candidate 32 rational example 01 changes data used in the quadratic-form certificates. -/
def candidate32RationalExample01Changes (i : Fin 7) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![-4, 0, 0, 0], ![0, 0, -4, -4], ![0, -1, -1, 5], ![0, -1, -1, -3]],
          ![![-4, 0, 0, 0], ![0, 0, 4, -4], ![0, -1, 1, 5], ![0, -1, 1, -3]],
          ![![0, -4, 0, 0], ![0, 0, -4, -4], ![-1, 0, -1, 5], ![-1, 0, -1, -3]],
          ![![0, -4, 0, 0], ![0, 0, 4, -4], ![-1, 0, 1, 5], ![-1, 0, 1, -3]],
          ![![0, 0, -4, 0], ![0, -4, 0, -4], ![-1, -1, 0, 5], ![-1, -1, 0, -3]],
          ![![0, 0, -4, 0], ![0, 4, 0, -4], ![-1, 1, 0, 5], ![-1, 1, 0, -3]],
          ![![-4, 0, 0, 0], ![0, -2, 0, 14], ![0, 1, -1, 5], ![0, -1, -1, 3]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate32RationalExample01Changes_checked :
    ∀ i : Fin 7,
      scaledMatrixTransferCheck candidate32RationalExample01Matrix
          (threeSquaresPlusMatrix 15) (candidate32RationalExample01Changes i) 4 =
        true :=
  by decide +kernel

/-- The candidate 32 rational example 01 good data used in the quadratic-form certificates. -/
def candidate32RationalExample01Good (w : Fin 3) (t : ℤ) : Bool :=
  decide ((w.val, t % 4) ∈ ([(0, 2), (0, 3), (1, 1), (2, 3)] : List (ℕ × ℤ)))

theorem candidate32RationalExample01Good_periodic (w : Fin 3) (t : ℤ) :
    candidate32RationalExample01Good w (t % 4) = candidate32RationalExample01Good w t :=
  by simp only [candidate32RationalExample01Good, Int.emod_emod]

/-- The finite residue data for candidate 32 rational example 01. -/
def candidate32RationalExample01Rows (r : Fin 8) : Fin 3 :=
  (#[0, 1, 0, 0, 0, 1, 0, 2] : Array (Fin 3)).getD r.val 0

theorem candidate32RationalExample01Rows_checked :
    rationalThreeSquaresTailRowCheck 15 60 candidate32RationalExample01Rows
        candidate32RationalExample01Good =
      true :=
  by decide +kernel

end Freely290
