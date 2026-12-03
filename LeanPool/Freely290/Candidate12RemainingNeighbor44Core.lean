/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate
public import LeanPool.Freely290.RegularDiagonalPeriodic

/-! # Candidate 12 remaining neighbor 44 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 remaining neighbor 44 computation. -/
def candidate12RemainingNeighbor44Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, 5], ![0, 0, 0, 10]]

/-- The candidate 12 remaining neighbor 44 changes data used in the quadratic-form certificates.
-/
def candidate12RemainingNeighbor44Changes (i : Fin 20) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![7, 3, 1, -1], ![0, -4, -6, -1], ![0, 3, -6, -1], ![0, -1, 2, -2]],
          ![![7, 3, -1, -1], ![0, -4, 6, -1], ![0, 3, 6, -1], ![0, -1, -2, -2]],
          ![![3, 7, 1, -1], ![-4, 0, -6, -1], ![3, 0, -6, -1], ![-1, 0, 2, -2]],
          ![![3, -1, -11, -3], ![3, -1, 3, 4], ![3, -1, 3, -3], ![-1, -2, -1, 1]],
          ![![1, -3, 11, 3], ![1, -3, -3, -4], ![1, -3, -3, 3], ![2, 1, 1, -1]],
          ![![3, 3, -11, 1], ![3, -4, 3, 1], ![3, 3, 3, 1], ![-1, -1, -1, 2]],
          ![![3, -3, -11, -1], ![3, 4, 3, -1], ![3, -3, 3, -1], ![-1, 1, -1, -2]],
          ![![1, 7, -1, -3], ![1, 0, 6, 4], ![1, 0, 6, -3], ![2, 0, -2, 1]],
          ![![1, 7, -1, 3], ![1, 0, 6, -4], ![1, 0, 6, 3], ![2, 0, -2, -1]],
          ![![3, 1, -1, -7], ![-4, 1, 6, 0], ![3, 1, 6, 0], ![-1, 2, -2, 0]],
          ![![3, 1, 11, -3], ![3, 1, -3, 4], ![3, 1, -3, -3], ![-1, 2, 1, 1]],
          ![![7, 3, -1, 1], ![0, -4, 6, 1], ![0, 3, 6, 1], ![0, -1, -2, 2]],
          ![![1, 3, 11, 3], ![1, 3, -3, -4], ![1, 3, -3, 3], ![2, -1, 1, -1]],
          ![![1, -3, 1, -7], ![1, 4, -6, 0], ![1, -3, -6, 0], ![2, 1, 2, 0]],
          ![![3, 1, -11, 3], ![3, 1, 3, -4], ![3, 1, 3, 3], ![-1, 2, -1, -1]],
          ![![1, -3, 11, -3], ![1, -3, -3, 4], ![1, -3, -3, -3], ![2, 1, 1, 1]],
          ![![1, 7, -5, -1], ![-3, -2, 0, -4], ![3, 1, 3, -3], ![0, -1, -4, 0]],
          ![![3, -1, 11, 3], ![3, -1, -3, -4], ![3, -1, -3, 3], ![-1, -2, 1, -1]],
          ![![1, 3, -1, -7], ![0, -1, 9, 1], ![3, -3, 0, -2], ![1, 2, 1, 1]],
          ![![1, -7, 1, 3], ![0, 1, -9, -1], ![3, -2, 0, -3], ![1, 1, -1, 2]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12RemainingNeighbor44Changes_checked :
    ∀ i : Fin 20,
      scaledMatrixTransferCheck candidate12RemainingNeighbor44Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneThree) 1 1)
          (candidate12RemainingNeighbor44Changes i) 7 =
        true :=
  by decide +kernel

/-- The candidate 12 remaining neighbor 44 good data used in the quadratic-form certificates. -/
def candidate12RemainingNeighbor44Good (w : Fin 6) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 7) ∈
      ([(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
          (2, 5), (2, 6), (3, 3), (3, 6), (5, 5)] :
        List (ℕ × ℤ)))

theorem candidate12RemainingNeighbor44Good_periodic (w : Fin 6) (n : ℤ) :
    candidate12RemainingNeighbor44Good w (n % 7) =
      candidate12RemainingNeighbor44Good w n :=
  by simp only [candidate12RemainingNeighbor44Good, Int.emod_emod]

/-- The finite residue data for candidate 12 remaining neighbor 44. -/
def candidate12RemainingNeighbor44Rows (r : Fin 252) : Fin 6 :=
  (#[0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 3, 0, 0, 3, 0, 1, 0, 1, 0, 5, 0, 0, 0, 0, 0, 0, 1, 0,
          0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
          3, 0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0,
          5, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0,
          0, 1, 2, 0, 0, 1, 3, 0, 0, 3, 0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0,
          0, 0, 1, 3, 0, 1, 0, 1, 0, 5, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0,
          0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 3, 0, 0, 3, 0, 0, 0, 1, 1, 2, 0, 0,
          0, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 1, 3, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0,
          0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0,
          0, 0, 0, 0, 0, 1, 2, 2] :
        Array (Fin 6)).getD
    r.val 0

theorem candidate12RemainingNeighbor44Rows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneOneThree) 1 25
        candidate12RemainingNeighbor44Rows candidate12RemainingNeighbor44Good =
      true :=
  by decide +kernel

end Freely290
