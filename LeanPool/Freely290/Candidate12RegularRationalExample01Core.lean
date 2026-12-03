/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate
public import LeanPool.Freely290.OneOneThreePeriodicDepth

/-! # Candidate 12 regular rational example 01 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 regular rational example 01 computation. -/
def candidate12RegularRationalExample01Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -2], ![0, 2, -1, -7], ![0, 0, 3, -2], ![0, 0, 0, 10]]

/-- The candidate 12 regular rational example 01 changes data used in the quadratic-form
certificates.
-/
def candidate12RegularRationalExample01Changes (i : Fin 5) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 3, 1, -3], ![0, 0, -6, -6], ![0, 0, 0, -6], ![1, 0, -2, -3]],
          ![![1, 3, -1, -3], ![0, 0, 6, -6], ![0, 0, 0, -6], ![1, 0, 2, -3]],
          ![![1, 1, 5, -3], ![0, 3, -3, -6], ![0, 0, 0, -6], ![1, 1, -1, -3]],
          ![![1, -1, 5, -3], ![0, -3, -3, -6], ![0, 0, 0, -6], ![1, -1, -1, -3]],
          ![![3, 1, 1, -3], ![0, 0, -6, -6], ![0, 0, 0, -6], ![0, 1, -2, -3]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12RegularRationalExample01Changes_checked :
    ∀ i : Fin 5,
      scaledMatrixTransferCheck candidate12RegularRationalExample01Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneThree) 1 7)
          (candidate12RegularRationalExample01Changes i) 3 =
        true :=
  by decide +kernel

/-- The candidate 12 regular rational example 01 good data used in the quadratic-form certificates.
-/
def candidate12RegularRationalExample01Good (w : Fin 2) (n : ℤ) : Bool :=
  decide ((w.val, n % 3) ∈ ([(0, 1), (0, 2), (1, 0)] : List (ℕ × ℤ)))

theorem candidate12RegularRationalExample01Good_periodic (w : Fin 2) (n : ℤ) :
    candidate12RegularRationalExample01Good w (n % 3) =
      candidate12RegularRationalExample01Good w n :=
  by simp only [candidate12RegularRationalExample01Good, Int.emod_emod]

/-- The finite residue data for candidate 12 regular rational example 01. -/
def candidate12RegularRationalExample01Rows (r : Fin 324) : Fin 2 :=
  (#[0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
          0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
          0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0] :
        Array (Fin 2)).getD
    r.val 0

theorem candidate12RegularRationalExample01Rows_checked :
    rationalPeriodicTailRowCheck (oneOneThreeDepthTwoPeriodic) 7 7
        candidate12RegularRationalExample01Rows candidate12RegularRationalExample01Good =
      true :=
  by decide +kernel

end Freely290
