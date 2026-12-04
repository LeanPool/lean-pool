/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 12 rational example 06 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 rational example 06 computation. -/
def candidate12RationalExample06Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 4], ![0, 0, 0, 10]]

/-- The candidate 12 rational example 06 changes data used in the quadratic-form certificates. -/
def candidate12RationalExample06Changes (i : Fin 27) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 1, 12, -71], ![3, -6, 0, 12], ![1, 1, 3, 37], ![-2, -2, 3, -20]],
          ![![1, 12, -1, 71], ![3, 0, 6, -12], ![1, 3, -1, -37], ![-2, 3, 2, 20]],
          ![![9, 7, 4, 71], ![0, 3, -6, -12], ![0, -3, -3, 30], ![0, 4, 1, 20]],
          ![![1, -1, -12, -71], ![3, 6, 0, 12], ![1, -1, -3, 37], ![-2, 2, -3, -20]],
          ![![1, -12, 1, 71], ![3, 0, -6, -12], ![1, -3, 1, -37], ![-2, -3, -2, 20]],
          ![![9, 4, -7, -71], ![0, -6, -3, 12], ![0, -3, 3, -30], ![0, 1, -4, -20]],
          ![![6, -4, 13, 4], ![0, -6, -3, -12], ![3, 1, -1, -37], ![3, -2, 2, 20]],
          ![![7, -4, 9, 71], ![3, 6, 0, -12], ![-3, 3, 0, 30], ![4, -1, 0, 20]],
          ![![7, 9, 4, -71], ![3, 0, -6, 12], ![-3, 0, -3, -30], ![4, 0, 1, -20]],
          ![![6, 4, 13, -4], ![0, 6, -3, 12], ![3, -1, -1, 37], ![3, 2, 2, -20]],
          ![![4, 9, -7, 71], ![-6, 0, -3, -12], ![-3, 0, 3, 30], ![1, 0, -4, 20]],
          ![![4, 7, 9, -71], ![-6, 3, 0, 12], ![-3, -3, 0, -30], ![1, 4, 0, -20]],
          ![![9, 4, 7, -71], ![0, -6, 3, 12], ![0, -3, -3, -30], ![0, 1, 4, -20]],
          ![![4, -7, 9, -71], ![-6, -3, 0, 12], ![-3, 3, 0, -30], ![1, -4, 0, -20]],
          ![![4, 9, 7, 71], ![-6, 0, 3, -12], ![-3, 0, -3, 30], ![1, 0, 4, 20]],
          ![![9, 7, -4, -71], ![0, 3, 6, 12], ![0, -3, 3, -30], ![0, 4, -1, -20]],
          ![![7, 4, 9, 71], ![3, -6, 0, -12], ![-3, -3, 0, 30], ![4, 1, 0, 20]],
          ![![7, 9, -4, 71], ![3, 0, 6, -12], ![-3, 0, 3, 30], ![4, 0, -1, 20]],
          ![![1, -1, 12, -71], ![3, 6, 0, 12], ![1, -1, 3, 37], ![-2, 2, 3, -20]],
          ![![1, -12, -1, 71], ![3, 0, 6, -12], ![1, -3, -1, -37], ![-2, -3, 2, 20]],
          ![![6, 4, -13, 4], ![0, 6, 3, -12], ![3, -1, 1, -37], ![3, 2, -2, 20]],
          ![![6, 4, 13, 4], ![0, 6, -3, -12], ![3, -1, -1, -37], ![3, 2, 2, 20]],
          ![![6, -4, 13, -4], ![0, -6, -3, 12], ![3, 1, -1, 37], ![3, -2, 2, -20]],
          ![![7, -4, 9, -71], ![3, 6, 0, 12], ![-3, 3, 0, -30], ![4, -1, 0, -20]],
          ![![1, 1, 12, 71], ![3, -6, 0, -12], ![1, 1, 3, -37], ![-2, -2, 3, 20]],
          ![![1, 1, -12, -71], ![3, -6, 0, 12], ![1, 1, -3, 37], ![-2, -2, -3, -20]],
          ![![1, 1, -12, 71], ![3, -6, 0, -12], ![1, 1, -3, -37], ![-2, -2, -3, 20]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12RationalExample06Changes_checked :
    ∀ i : Fin 27,
      scaledMatrixTransferCheck candidate12RationalExample06Matrix
          (threeSquaresPlusMatrix 67) (candidate12RationalExample06Changes i) 9 =
        true :=
  by decide +kernel

/-- The candidate 12 rational example 06 good data used in the quadratic-form certificates. -/
def candidate12RationalExample06Good (w : Fin 7) (t : ℤ) : Bool :=
  decide
    ((w.val, t % 9) ∈
      ([(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (2, 0),
          (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 8), (4, 3), (6, 6), (6, 7)] :
        List (ℕ × ℤ)))

theorem candidate12RationalExample06Good_periodic (w : Fin 7) (t : ℤ) :
    candidate12RationalExample06Good w (t % 9) = candidate12RationalExample06Good w t :=
  by simp only [candidate12RationalExample06Good, Int.emod_emod]

/-- The finite residue data for candidate 12 rational example 06. -/
def candidate12RationalExample06Rows (r : Fin 72) : Fin 7 :=
  (#[0, 0, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0,
          0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
          2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2] :
        Array (Fin 7)).getD
    r.val 0

theorem candidate12RationalExample06Rows_checked :
    rationalThreeSquaresTailRowCheck 67 2412 candidate12RationalExample06Rows
        candidate12RationalExample06Good =
      true :=
  by decide +kernel

end Freely290
