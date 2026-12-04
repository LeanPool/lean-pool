/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 32 rational example 02 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 32 rational example 02 computation. -/
def candidate32RationalExample02Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -2], ![0, 2, -1, -3], ![0, 0, 5, -7], ![0, 0, 0, 13]]

/-- The candidate 32 rational example 02 changes data used in the quadratic-form certificates. -/
def candidate32RationalExample02Changes (i : Fin 7) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![-4, -1, -1, -1], ![0, 1, -3, 1], ![0, -1, -1, 7], ![0, -1, -1, -1]],
          ![![-4, -1, 1, -1], ![0, 1, 3, 1], ![0, -1, 1, 7], ![0, -1, 1, -1]],
          ![![-1, -4, -1, -1], ![1, 0, -3, 1], ![-1, 0, -1, 7], ![-1, 0, -1, -1]],
          ![![-1, -4, 1, -1], ![1, 0, 3, 1], ![-1, 0, 1, 7], ![-1, 0, 1, -1]],
          ![![-1, -1, -4, -1], ![1, -3, 0, 1], ![-1, -1, 0, 7], ![-1, -1, 0, -1]],
          ![![-1, 1, -4, -1], ![1, 3, 0, 1], ![-1, 1, 0, 7], ![-1, 1, 0, -1]],
          ![![-4, -1, -1, 1], ![0, 1, -3, -1], ![0, -1, -1, -7], ![0, -1, -1, 1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate32RationalExample02Changes_checked :
    ∀ i : Fin 7,
      scaledMatrixTransferCheck candidate32RationalExample02Matrix
          (threeSquaresPlusMatrix 19) (candidate32RationalExample02Changes i) 4 =
        true :=
  by decide +kernel

/-- The candidate 32 rational example 02 good data used in the quadratic-form certificates. -/
def candidate32RationalExample02Good (w : Fin 3) (t : ℤ) : Bool :=
  decide ((w.val, t % 4) ∈ ([(0, 2), (0, 3), (1, 1), (2, 3)] : List (ℕ × ℤ)))

theorem candidate32RationalExample02Good_periodic (w : Fin 3) (t : ℤ) :
    candidate32RationalExample02Good w (t % 4) = candidate32RationalExample02Good w t :=
  by simp only [candidate32RationalExample02Good, Int.emod_emod]

/-- The finite residue data for candidate 32 rational example 02. -/
def candidate32RationalExample02Rows (r : Fin 8) : Fin 3 :=
  (#[0, 1, 0, 0, 0, 1, 0, 2] : Array (Fin 3)).getD r.val 0

theorem candidate32RationalExample02Rows_checked :
    rationalThreeSquaresTailRowCheck 19 76 candidate32RationalExample02Rows
        candidate32RationalExample02Good =
      true :=
  by decide +kernel

end Freely290
