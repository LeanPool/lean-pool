/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 12 delta 240 transfer core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 delta 240 computation. -/
def candidate12Delta240Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -4], ![0, 0, 3, 1], ![0, 0, 0, 10]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate12Delta240ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![0, 14, 14, -112], ![7, 0, 7, 42], ![7, 0, 0, -42], ![0, 0, 7, -28]],
    ![![0, 14, 14, -112], ![7, 7, 0, 42], ![7, 0, 0, -42], ![0, 7, 0, -28]],
    ![![14, 0, 14, -112], ![0, 7, 7, 42], ![0, 7, 0, -42], ![0, 0, 7, -28]],
    ![![2, 14, 18, -68], ![0, 7, -7, -42], ![-6, 0, 2, -48], ![-2, 7, 3, -2]],
    ![![2, 6, -22, -68], ![1, 3, -4, 78], ![-2, -6, -6, 12], ![5, 1, -6, -2]],
    ![![2, 10, -2, 172], ![-5, -4, -9, 18], ![6, 2, -6, 12], ![1, -2, -1, 58]],
    ![![14, 2, -18, -68], ![7, 0, 7, -42], ![0, -6, -2, -48], ![7, -2, -3, -2]],
    ![![2, 14, 6, 148], ![-8, 7, -3, -18], ![-2, 0, -6, 48], ![2, 7, -1, 22]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate12Delta240ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![6, -2, 14, 148], ![-3, 8, 7, -18], ![-6, 2, 0, 48], ![-1, -2, 7, 22]],
    ![![14, 2, 18, -68], ![7, 0, -7, -42], ![0, -6, 2, -48], ![7, -2, 3, -2]],
    ![![2, 16, -18, -32], ![4, -3, -1, -78], ![6, 6, 2, -12], ![-2, 5, -3, -38]],
    ![![2, 14, -6, 148], ![-8, 7, 3, -18], ![-2, 0, 6, 48], ![2, 7, 1, 22]],
    ![![0, 14, 14, 112], ![7, 7, 0, -42], ![6, -2, 6, 12], ![-1, 5, 6, -2]],
    ![![6, 14, 2, 148], ![-3, 7, -8, -18], ![-6, 0, -2, 48], ![-1, 7, 2, 22]],
    ![![14, 2, 6, -148], ![7, -8, -3, 18], ![0, -2, -6, -48], ![7, 2, -1, -22]],
    ![![14, 6, 2, 148], ![7, -3, -8, -18], ![0, -6, -2, 48], ![7, -1, 2, 22]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate12Delta240ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, -6, 14, -148], ![-8, 3, 7, 18], ![-2, 6, 0, -48], ![2, 1, 7, -22]],
    ![![2, 22, 6, 68], ![1, 4, 3, -78], ![-2, 6, -6, -12], ![5, 6, 1, 2]],
    ![![2, 24, -2, 32], ![-1, 2, -6, -72], ![6, 2, -6, 12], ![-3, 6, -4, 8]],
    ![![0, -14, 14, -112], ![7, 0, 7, 42], ![6, -6, -2, -12], ![-1, -6, 5, 2]],
    ![![2, 2, -10, 172], ![-5, 9, 4, 18], ![6, 6, -2, 12], ![1, 1, 2, 58]],
    ![![14, 2, -6, -148], ![0, -11, -2, -12], ![0, -2, 6, -48], ![0, -1, -4, -52]],
    ![![14, 6, 18, 52], ![7, -7, 0, -42], ![0, 2, 6, -48], ![7, 3, 2, -2]],
    ![![2, 18, 14, 68], ![0, -7, 7, 42], ![-6, 2, 0, 48], ![-2, 3, 7, 2]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate12Delta240ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, 6, 14, -148], ![-8, -3, 7, 18], ![-2, -6, 0, -48], ![2, -1, 7, -22]],
    ![![14, 6, -18, -52], ![0, -10, -5, 12], ![0, 2, -6, 48], ![0, 0, -7, -28]],
    ![![0, 14, -14, -112], ![7, 0, -7, 42], ![6, 6, 2, -12], ![-1, 6, -5, 2]],
    ![![6, 14, -2, -148], ![-3, 7, 8, 18], ![-6, 0, 2, -48], ![-1, 7, -2, -22]],
    ![![2, -16, -18, -32], ![4, 3, -1, -78], ![6, -6, 2, -12], ![-2, -5, -3, -38]],
    ![![6, 2, 14, -148], ![-3, -8, 7, 18], ![-6, -2, 0, -48], ![-1, 2, 7, -22]],
    ![![2, 18, -16, 32], ![4, 1, 3, 78], ![6, -2, -6, 12], ![-2, 3, -5, 38]],
    ![![2, -22, -6, -68], ![1, -4, -3, 78], ![-2, -6, 6, 12], ![5, -6, -1, -2]]]

/-- The change-of-basis matrices at indices 32 through 39. -/
def candidate12Delta240ChangesPart04 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![14, 6, -2, -148], ![0, 2, 11, -12], ![0, -6, 2, -48], ![0, 4, 1, -52]],
    ![![0, -14, 14, 112], ![7, -7, 0, -42], ![6, 2, 6, 12], ![-1, -5, 6, -2]],
    ![![2, -18, 14, 68], ![0, 7, 7, 42], ![-6, -2, 0, 48], ![-2, -3, 7, 2]],
    ![![2, 2, 10, -172], ![-6, 8, 5, 12], ![6, 6, 2, -12], ![0, 0, 7, -28]],
    ![![2, 16, 18, -32], ![4, -3, 1, -78], ![6, 6, -2, -12], ![-2, 5, 3, -38]],
    ![![14, 2, -18, 68], ![0, 5, 4, 72], ![0, -6, -2, 48], ![0, 3, -6, 32]],
    ![![6, 14, -18, 52], ![-10, 0, -5, -12], ![2, 0, -6, -48], ![0, 0, -7, 28]],
    ![![2, -2, -10, -172], ![-6, -8, -5, 12], ![6, -6, -2, -12], ![0, 0, -7, -28]]]

/-- The change-of-basis matrices at indices 40 through 47. -/
def candidate12Delta240ChangesPart05 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, 10, -2, -172], ![-6, 5, -8, 12], ![6, 2, -6, -12], ![0, 7, 0, -28]],
    ![![2, -10, 2, -172], ![-6, -5, 8, 12], ![6, -2, 6, -12], ![0, -7, 0, -28]],
    ![![2, 6, 22, 68], ![-2, -6, -1, 72], ![-2, -6, 6, -12], ![-4, 2, 5, 32]],
    ![![2, 14, -18, -68], ![0, 7, 7, -42], ![-6, 0, -2, -48], ![-2, 7, -3, -2]],
    ![![0, -14, -14, 112], ![7, 0, -7, -42], ![6, -6, 2, 12], ![-1, -6, -5, -2]],
    ![![2, -2, 10, 172], ![-6, -8, 5, -12], ![6, -6, 2, 12], ![0, 0, 7, 28]],
    ![![2, -10, -2, 172], ![-6, -5, -8, -12], ![6, -2, -6, 12], ![0, -7, 0, 28]],
    ![![6, 10, 10, -148], ![-5, -6, 8, -12], ![-2, 6, 6, 12], ![-3, 2, 2, -52]]]

/-- The change-of-basis matrices at indices 48 through 53. -/
def candidate12Delta240ChangesPart06 : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![6, 10, 10, 148], ![-5, -6, 8, 12], ![-2, 6, 6, -12], ![-3, 2, 2, 52]],
    ![![6, -10, -10, -148], ![-5, 6, -8, -12], ![-2, -6, -6, 12], ![-3, -2, -2, -52]],
    ![![6, -10, -10, 148], ![-5, 6, -8, 12], ![-2, -6, -6, -12], ![-3, -2, -2, 52]],
    ![![2, -6, -22, -68], ![-2, 6, 1, -72], ![-2, 6, -6, 12], ![-4, -2, -5, -32]],
    ![![0, 14, 14, 112], ![7, 0, 7, -42], ![6, 6, -2, 12], ![-1, 6, 5, -2]],
    ![![2, 10, 2, 172], ![-6, 5, 8, -12], ![6, 2, 6, 12], ![0, 7, 0, 28]]]

/-- The candidate 12 delta 240 changes data used in the quadratic-form certificates. -/
def candidate12Delta240Changes (i : Fin 54) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate12Delta240ChangesPart00
      (Fin.append
        candidate12Delta240ChangesPart01
        candidate12Delta240ChangesPart02))
    (Fin.append
      (Fin.append
        candidate12Delta240ChangesPart03
        candidate12Delta240ChangesPart04)
      (Fin.append
        candidate12Delta240ChangesPart05
        candidate12Delta240ChangesPart06))) i

theorem candidate12Delta240Changes_checked :
    ∀ i : Fin 54,
      scaledMatrixTransferCheck candidate12Delta240Matrix (threeSquaresPlusMatrix 60)
          (candidate12Delta240Changes i) 14 =
        true :=
  by decide +kernel

/-- The candidate 12 delta 240 good data used in the quadratic-form certificates. -/
def candidate12Delta240Good (w : Fin 4) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 14) ∈
      ([(0, 0), (0, 1), (0, 3), (0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (0, 11), (0, 12),
          (0, 13), (1, 1), (1, 2), (1, 3), (1, 5), (1, 7), (1, 8), (1, 9), (1, 13),
          (2, 4), (3, 11)] :
        List (ℕ × ℤ)))

theorem candidate12Delta240Good_periodic (w : Fin 4) (n : ℤ) :
    candidate12Delta240Good w (n % 14) = candidate12Delta240Good w n := by
  simp only [candidate12Delta240Good, Int.emod_emod]

/-- The finite residue data for candidate 12 delta 240. -/
def candidate12Delta240Rows (r : Fin 56) : Fin 4 :=
  (#[0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0,
          0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0,
          1] :
        Array (Fin 4)).getD
    r.val 0

theorem candidate12Delta240Rows_checked :
    rationalThreeSquaresTailRowCheck 60 540 candidate12Delta240Rows
        candidate12Delta240Good =
      true :=
  by decide +kernel

end Freely290
