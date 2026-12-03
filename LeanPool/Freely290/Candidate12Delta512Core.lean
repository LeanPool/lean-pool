/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate
public import LeanPool.Freely290.OneOneThreePeriodicDepth

/-! # Candidate 12 delta 512 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 delta 512 computation. -/
def candidate12Delta512Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, 3], ![0, 0, 0, 10]]

/-- The candidate 12 delta 512 changes data used in the quadratic-form certificates. -/
def candidate12Delta512Changes (i : Fin 9) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![0, 0, 4, -20], ![1, 3, 0, 3], ![0, 0, 4, 4], ![-1, 1, 0, -3]],
          ![![0, 4, 0, -12], ![3, 0, 1, 5], ![0, 0, 4, -4], ![1, 0, -1, -5]],
          ![![4, 0, 4, -4], ![0, 3, -2, -1], ![0, 0, 0, -12], ![0, 1, 2, 1]],
          ![![0, 0, 4, -20], ![1, -3, 0, 3], ![0, 0, 4, 4], ![-1, -1, 0, -3]],
          ![![0, 4, 4, -4], ![3, 0, -2, -1], ![0, 0, 0, -12], ![1, 0, 2, 1]],
          ![![4, 0, 0, -12], ![0, 2, 4, 5], ![0, 2, -2, -4], ![0, 0, 2, -5]],
          ![![0, 4, 0, 12], ![3, 0, 1, -5], ![0, 0, 4, 4], ![1, 0, -1, 5]],
          ![![0, 4, 4, -4], ![1, -2, 4, -1], ![-2, 0, 2, 4], ![0, 0, 1, -7]],
          ![![0, 0, -8, 4], ![0, 1, 0, -15], ![1, -2, -1, -4], ![1, 1, -1, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12Delta512Changes_checked :
    ∀ i : Fin 9,
      scaledMatrixTransferCheck candidate12Delta512Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneThree) 1 24)
          (candidate12Delta512Changes i) 4 =
        true :=
  by decide +kernel

/-- The candidate 12 delta 512 good data used in the quadratic-form certificates. -/
def candidate12Delta512Good (w : Fin 5) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 4) ∈
      ([(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (4, 1), (4, 3)] :
        List (ℕ × ℤ)))

theorem candidate12Delta512Good_periodic (w : Fin 5) (n : ℤ) :
    candidate12Delta512Good w (n % 4) = candidate12Delta512Good w n := by
  simp only [candidate12Delta512Good, Int.emod_emod]

/-- The finite residue data for candidate 12 delta 512. -/
def candidate12Delta512Rows (r : Fin 324) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0] :
        Array (Fin 5)).getD
    r.val 0

theorem candidate12Delta512Rows_checked :
    rationalPeriodicTailRowCheck (oneOneThreeDepthTwoPeriodic) 24 384
        candidate12Delta512Rows candidate12Delta512Good =
      true :=
  by decide +kernel

end Freely290
