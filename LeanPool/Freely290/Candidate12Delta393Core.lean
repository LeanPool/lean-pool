/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalCanonicalPeriodicResidueCheck
public import LeanPool.Freely290.OneTwoFiveCanonicalResidues

/-! # Candidate 12 delta 393 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 delta 393 computation. -/
def candidate12Delta393Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -2], ![0, 0, 3, -1], ![0, 0, 0, 10]]

/-- The candidate 12 delta 393 changes data used in the quadratic-form certificates. -/
def candidate12Delta393Changes (i : Fin 18) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![16, 24, 8, -56], ![0, -8, 24, 72], ![0, 8, 8, 504], ![0, 8, 8, -136]],
          ![![4, 0, 52, -56], ![-4, 16, -4, 72], ![-4, 0, 12, 504], ![-4, 0, 12, -136]],
          ![![6, 6, 12, -1366], ![-8, -8, 16, 72], ![-6, 10, 4, -282],
            ![-2, -2, -4, -398]],
          ![![6, -6, 12, -1366], ![-8, 8, 16, 72], ![-6, -10, 4, -282],
            ![-2, 2, -4, -398]],
          ![![10, 28, -18, -56], ![-2, 4, 26, 72], ![6, 4, 2, 504], ![6, 4, 2, -136]],
          ![![6, 6, 12, 1366], ![-8, -8, 16, -72], ![-6, 10, 4, 282], ![-2, -2, -4, 398]],
          ![![6, -6, 12, 1366], ![-8, 8, 16, -72], ![-6, -10, 4, 282], ![-2, 2, -4, 398]],
          ![![1, 26, -33, -56], ![-11, 2, 11, 72], ![-3, 2, -13, 504],
            ![-3, 2, -13, -136]],
          ![![1, -30, 23, -56], ![5, 10, 19, 72], ![5, -6, 3, 504], ![5, -6, 3, -136]],
          ![![6, 6, -12, -1366], ![-8, -8, -16, 72], ![-6, 10, -4, -282],
            ![-2, -2, 4, -398]],
          ![![6, 6, -12, 1366], ![-8, -8, -16, -72], ![-6, 10, -4, 282],
            ![-2, -2, 4, 398]],
          ![![2, 26, 32, -206], ![-9, -5, 0, -465], ![-6, 2, 16, 282], ![-3, 9, 0, 5]],
          ![![2, 26, 32, 206], ![-9, -5, 0, 465], ![-6, 2, 16, -282], ![-3, 9, 0, -5]],
          ![![2, -26, 32, -206], ![-9, 5, 0, -465], ![-6, -2, 16, 282], ![-3, -9, 0, 5]],
          ![![2, -26, 32, 206], ![-9, 5, 0, 465], ![-6, -2, 16, -282], ![-3, -9, 0, -5]],
          ![![1, 30, 23, -56], ![5, -10, 19, 72], ![5, 6, 3, 504], ![5, 6, 3, -136]],
          ![![4, 0, -52, -56], ![-4, 16, 4, 72], ![-4, 0, -12, 504], ![-4, 0, -12, -136]],
          ![![10, 28, 18, -56], ![-2, 4, -26, 72], ![6, 4, -2, 504], ![6, 4, -2, -136]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate12Delta393Changes_checked :
    ∀ i : Fin 18,
      scaledMatrixTransferCheck candidate12Delta393Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneTwoFive) 1 3930)
          (candidate12Delta393Changes i) 16 =
        true :=
  by decide +kernel

/-- The candidate 12 delta 393 good data used in the quadratic-form certificates. -/
def candidate12Delta393Good (w : Fin 11) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 16) ∈
      ([(0, 2), (0, 6), (0, 10), (0, 14), (1, 1), (1, 2), (1, 5), (1, 6), (1, 7), (1, 9),
          (1, 13), (1, 14), (2, 2), (2, 3), (2, 6), (2, 7), (2, 10), (2, 11), (2, 14),
          (2, 15), (3, 1), (3, 5), (3, 9), (3, 13), (4, 3), (4, 10), (4, 11), (5, 1),
          (5, 5), (5, 9), (5, 13), (5, 15), (6, 15), (10, 3), (10, 7), (10, 11)] :
        List (ℕ × ℤ)))

theorem candidate12Delta393Good_periodic (w : Fin 11) (n : ℤ) :
    candidate12Delta393Good w (n % 16) = candidate12Delta393Good w n := by
  simp only [candidate12Delta393Good, Int.emod_emod]

/-- The finite residue data for candidate 12 delta 393. -/
def candidate12Delta393Rows (r : Fin 400) : Fin 11 :=
  (#[0, 1, 0, 2, 0, 5, 0, 1, 0, 1, 4, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 2,
          0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 0, 2, 0, 1, 0, 2, 0, 1, 0,
          10, 0, 1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0,
          1, 0, 2, 0, 1, 0, 1, 0, 1, 2, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 0, 2,
          0, 1, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0,
          1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 2, 0, 1, 0, 1, 0, 1, 0, 10, 0, 1, 0, 2, 0,
          1, 0, 2, 0, 3, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2,
          0, 1, 2, 2, 0, 1, 0, 10, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 0, 2, 0, 1, 1, 2, 0, 1,
          0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 4, 0, 1, 0, 2, 0,
          1, 0, 2, 0, 5, 0, 1, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 0, 2,
          0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 2, 2, 0, 1, 0,
          10, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 2, 0, 1, 1, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0,
          1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 6, 0, 1, 0, 2, 0, 1, 0, 1, 0, 5, 0, 2,
          0, 1, 0, 2, 0, 1, 0, 10, 0, 1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 2, 0, 1,
          0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 0, 10, 0, 1, 0, 2] :
        Array (Fin 11)).getD
    r.val 0

theorem candidate12Delta393Rows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneTwoFive) 3930 393000
        candidate12Delta393Rows candidate12Delta393Good =
      true :=
  by decide +kernel

end Freely290
