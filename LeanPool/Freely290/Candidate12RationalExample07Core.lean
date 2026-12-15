/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 12 rational example 07 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 rational example 07 computation. -/
def candidate12RationalExample07Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -4], ![0, 0, 3, 6], ![0, 0, 0, 10]]

/-- The candidate 12 rational example 07 changes data used in the quadratic-form certificates. -/
def candidate12RationalExample07Changes (i : Fin 27) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![9, 1, 5, -49], ![0, -7, 1, 10], ![0, -1, -5, -32], ![0, -1, 4, -14]],
          ![![1, 5, 9, -49], ![-7, 1, 0, 10], ![-1, -5, 0, -32], ![-1, 4, 0, -14]],
          ![![3, 9, 6, 30], ![-5, 3, -4, 10], ![-1, -3, 1, 47], ![-2, 3, 2, -14]],
          ![![3, -6, 9, -30], ![-5, 4, 3, -10], ![-1, -1, -3, -47], ![-2, -2, 3, 14]],
          ![![5, 9, -1, -49], ![1, 0, 7, 10], ![-5, 0, 1, -32], ![4, 0, 1, -14]],
          ![![3, -7, -7, -49], ![-3, 4, -5, 10], ![3, -1, -1, 47], ![-3, -2, -2, -14]],
          ![![9, 1, -5, -49], ![0, -7, -1, 10], ![0, -1, 5, -32], ![0, -1, -4, -14]],
          ![![1, -5, 9, 49], ![-7, -1, 0, -10], ![-1, 5, 0, 32], ![-1, -4, 0, 14]],
          ![![3, 9, -6, -30], ![-5, 3, 4, -10], ![-1, -3, -1, -47], ![-2, 3, -2, 14]],
          ![![3, 7, -7, 49], ![-3, -4, -5, -10], ![3, 1, -1, -47], ![-3, 2, -2, 14]],
          ![![5, 9, 1, 49], ![1, 0, -7, -10], ![-5, 0, -1, 32], ![4, 0, -1, 14]],
          ![![3, 6, 9, 30], ![-5, -4, 3, 10], ![-1, 1, -3, 47], ![-2, 2, 3, -14]],
          ![![9, 5, -1, -49], ![0, 1, 7, 10], ![0, -5, 1, -32], ![0, 4, 1, -14]],
          ![![5, 1, 9, -49], ![1, -7, 0, 10], ![-5, -1, 0, -32], ![4, -1, 0, -14]],
          ![![1, 9, -5, -49], ![-7, 0, -1, 10], ![-1, 0, 5, -32], ![-1, 0, -4, -14]],
          ![![9, 5, 1, -49], ![0, 1, -7, 10], ![0, -5, -1, -32], ![0, 4, -1, -14]],
          ![![5, -1, 9, 49], ![1, 7, 0, -10], ![-5, 1, 0, 32], ![4, 1, 0, 14]],
          ![![1, 9, 5, 49], ![-7, 0, 1, -10], ![-1, 0, -5, 32], ![-1, 0, 4, 14]],
          ![![3, 7, 7, 49], ![-3, -4, 5, -10], ![3, 1, 1, -47], ![-3, 2, 2, 14]],
          ![![3, 6, -9, 30], ![-5, -4, -3, 10], ![-1, 1, 3, 47], ![-2, 2, -3, -14]],
          ![![3, -9, 6, -30], ![-5, -3, -4, -10], ![-1, 3, 1, -47], ![-2, -3, 2, 14]],
          ![![9, 5, -1, 49], ![0, 1, 7, -10], ![0, -5, 1, 32], ![0, 4, 1, 14]],
          ![![3, -7, 7, -49], ![-3, 4, 5, 10], ![3, -1, 1, 47], ![-3, -2, 2, -14]],
          ![![1, 9, 5, -49], ![-7, 0, 1, 10], ![-1, 0, -5, -32], ![-1, 0, 4, -14]],
          ![![3, -6, -9, -30], ![-5, 4, -3, -10], ![-1, -1, 3, -47], ![-2, -2, -3, 14]],
          ![![9, 1, 5, 49], ![0, -7, 1, -10], ![0, -1, -5, 32], ![0, -1, 4, 14]],
          ![![1, 9, -5, 49], ![-7, 0, -1, -10], ![-1, 0, 5, 32], ![-1, 0, -4, 14]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12RationalExample07Changes_checked :
    ∀ i : Fin 27,
      scaledMatrixTransferCheck candidate12RationalExample07Matrix
          (threeSquaresPlusMatrix 79) (candidate12RationalExample07Changes i) 9 =
        true :=
  by decide +kernel

/-- The candidate 12 rational example 07 good data used in the quadratic-form certificates. -/
def candidate12RationalExample07Good (w : Fin 7) (t : ℤ) : Bool :=
  decide
    ((w.val, t % 9) ∈
      ([(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (2, 0),
          (2, 2), (2, 3), (2, 4), (2, 5), (2, 7), (2, 8), (4, 3), (6, 1), (6, 6)] :
        List (ℕ × ℤ)))

theorem candidate12RationalExample07Good_periodic (w : Fin 7) (t : ℤ) :
    candidate12RationalExample07Good w (t % 9) = candidate12RationalExample07Good w t :=
  by simp only [candidate12RationalExample07Good, Int.emod_emod]

/-- The finite residue data for candidate 12 rational example 07. -/
def candidate12RationalExample07Rows (r : Fin 72) : Fin 7 :=
  (#[0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0,
          0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
          6, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2] :
        Array (Fin 7)).getD
    r.val 0

theorem candidate12RationalExample07Rows_checked :
    rationalThreeSquaresTailRowCheck 79 2844 candidate12RationalExample07Rows
        candidate12RationalExample07Good =
      true :=
  by decide +kernel

end Freely290
