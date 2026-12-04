/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 12 rational example 00 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 rational example 00 computation. -/
def candidate12RationalExample00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, -5], ![0, 0, 0, 10]]

/-- The candidate 12 rational example 00 changes data used in the quadratic-form certificates. -/
def candidate12RationalExample00Changes (i : Fin 10) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![0, 0, 4, -8], ![1, 3, 2, 1], ![0, 0, 4, 0], ![-1, 1, 2, -1]],
          ![![0, 0, 4, -8], ![1, -3, 2, 1], ![0, 0, 4, 0], ![-1, -1, 2, -1]],
          ![![0, 4, 4, -4], ![3, 0, 2, 2], ![0, 0, 4, 0], ![1, 0, 2, -2]],
          ![![4, 0, 4, -4], ![2, 3, 0, 2], ![4, 0, 0, 0], ![2, 1, 0, -2]],
          ![![0, 4, 0, -8], ![1, 2, 3, 1], ![0, 4, 0, 0], ![-1, 2, 1, -1]],
          ![![4, 0, 0, -8], ![0, 3, 2, -2], ![0, 0, 2, -6], ![0, 1, 0, -4]],
          ![![0, 4, 0, -8], ![1, 2, -3, 1], ![0, 4, 0, 0], ![-1, 2, -1, -1]],
          ![![0, 4, 4, -4], ![1, 2, -2, -4], ![0, 4, 0, 0], ![-1, 2, 0, -2]],
          ![![4, 0, 0, -8], ![2, 1, 3, 1], ![4, 0, 0, 0], ![2, -1, 1, -1]],
          ![![4, 0, 0, -8], ![2, 1, -3, 1], ![4, 0, 0, 0], ![2, -1, -1, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12RationalExample00Changes_checked :
    ∀ i : Fin 10,
      scaledMatrixTransferCheck candidate12RationalExample00Matrix
          (threeSquaresPlusMatrix 3) (candidate12RationalExample00Changes i) 4 =
        true :=
  by decide +kernel

/-- The candidate 12 rational example 00 good data used in the quadratic-form certificates. -/
def candidate12RationalExample00Good (w : Fin 3) (t : ℤ) : Bool :=
  decide ((w.val, t % 4) ∈ ([(0, 1), (0, 2), (0, 3), (2, 3)] : List (ℕ × ℤ)))

theorem candidate12RationalExample00Good_periodic (w : Fin 3) (t : ℤ) :
    candidate12RationalExample00Good w (t % 4) = candidate12RationalExample00Good w t :=
  by simp only [candidate12RationalExample00Good, Int.emod_emod]

/-- The finite residue data for candidate 12 rational example 00. -/
def candidate12RationalExample00Rows (r : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 2] : Array (Fin 3)).getD r.val 0

theorem candidate12RationalExample00Rows_checked :
    rationalThreeSquaresTailRowCheck 3 12 candidate12RationalExample00Rows
        candidate12RationalExample00Good =
      true :=
  by decide +kernel

end Freely290
