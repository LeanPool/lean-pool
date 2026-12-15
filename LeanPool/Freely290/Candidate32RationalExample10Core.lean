/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 32 rational example 10 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 32 rational example 10 computation. -/
def candidate32RationalExample10Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -2], ![0, 2, -1, -1], ![0, 0, 5, 3], ![0, 0, 0, 13]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate32RationalExample10ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![-24, -3, -6, -6], ![0, -3, -6, 42], ![0, -9, 6, 6], ![0, -3, -6, -6]],
    ![![-24, -6, -3, -6], ![0, -6, -3, 42], ![0, 6, -9, 6], ![0, -6, -3, -6]],
    ![![-3, -24, -6, -6], ![-3, 0, -6, 42], ![-9, 0, 6, 6], ![-3, 0, -6, -6]],
    ![![-24, -3, 6, -6], ![0, -3, 6, 42], ![0, -9, -6, 6], ![0, -3, 6, -6]],
    ![![-24, -6, 3, -6], ![0, -6, 3, 42], ![0, 6, 9, 6], ![0, -6, 3, -6]],
    ![![-3, -24, 6, -6], ![-3, 0, 6, 42], ![-9, 0, -6, 6], ![-3, 0, 6, -6]],
    ![![-6, -24, -3, -6], ![-6, 0, -3, 42], ![6, 0, -9, 6], ![-6, 0, -3, -6]],
    ![![-6, -3, -24, -6], ![-6, -3, 0, 42], ![6, -9, 0, 6], ![-6, -3, 0, -6]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate32RationalExample10ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![-24, -1, 5, -13], ![0, 15, -3, -21], ![0, -3, -9, -15], ![0, -1, 5, -13]],
    ![![-24, -3, 3, -15], ![0, 13, 11, -7], ![0, 7, -7, -13], ![0, -3, 3, -15]],
    ![![-24, -1, -5, -13], ![0, 15, 3, -21], ![0, -3, 9, -15], ![0, -1, -5, -13]],
    ![![-24, -1, 7, -1], ![0, -17, -1, 7], ![0, -3, -3, -27], ![0, -1, 7, -1]],
    ![![-1, -24, -5, -13], ![15, 0, 3, -21], ![-3, 0, 9, -15], ![-1, 0, -5, -13]],
    ![![-3, 3, -24, -15], ![13, 11, 0, -7], ![7, -7, 0, -13], ![-3, 3, 0, -15]],
    ![![-3, -6, -24, -6], ![-3, -6, 0, 42], ![-9, 6, 0, 6], ![-3, -6, 0, -6]],
    ![![-1, -24, 5, -13], ![15, 0, -3, -21], ![-3, 0, -9, -15], ![-1, 0, 5, -13]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate32RationalExample10ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![-5, 1, -24, -13], ![3, -15, 0, -21], ![9, 3, 0, -15], ![-5, 1, 0, -13]],
    ![![-1, -24, 7, -1], ![-17, 0, -1, 7], ![-3, 0, -3, -27], ![-1, 0, 7, -1]],
    ![![-3, -24, 3, -15], ![13, 0, 11, -7], ![7, 0, -7, -13], ![-3, 0, 3, -15]],
    ![![-6, -24, 3, -6], ![-6, 0, 3, 42], ![6, 0, 9, 6], ![-6, 0, 3, -6]],
    ![![-3, -3, -24, -15], ![13, -11, 0, -7], ![7, 7, 0, -13], ![-3, -3, 0, -15]],
    ![![-1, -5, -24, -13], ![15, 3, 0, -21], ![-3, 9, 0, -15], ![-1, -5, 0, -13]],
    ![![-3, 6, -24, -6], ![-3, 6, 0, 42], ![-9, -6, 0, 6], ![-3, 6, 0, -6]],
    ![![-6, 3, -24, -6], ![-6, 3, 0, 42], ![6, 9, 0, 6], ![-6, 3, 0, -6]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate32RationalExample10ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![-1, -24, -5, 13], ![15, 0, 3, 21], ![-3, 0, 9, 15], ![-1, 0, -5, 13]],
    ![![-1, -24, 7, 1], ![-17, 0, -1, -7], ![-3, 0, -3, 27], ![-1, 0, 7, 1]],
    ![![-1, -24, -7, 1], ![-17, 0, 1, -7], ![-3, 0, 3, 27], ![-1, 0, -7, 1]],
    ![![-24, -3, -3, -15], ![0, 15, -3, -21], ![0, 3, -9, 15], ![0, -3, -3, -15]],
    ![![-3, -24, -3, -15], ![15, 0, -3, -21], ![3, 0, -9, 15], ![-3, 0, -3, -15]],
    ![![-3, -3, -24, -15], ![15, -3, 0, -21], ![3, -9, 0, 15], ![-3, -3, 0, -15]],
    ![![-1, -24, 5, 13], ![15, 0, -3, 21], ![-3, 0, -9, 15], ![-1, 0, 5, 13]],
    ![![-1, -24, -7, -1], ![-17, 0, 1, 7], ![-3, 0, 3, -27], ![-1, 0, -7, -1]]]

/-- The change-of-basis matrices at indices 32 through 36. -/
def candidate32RationalExample10ChangesPart04 : Fin 5 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![-24, -1, -7, -1], ![0, -17, 1, 7], ![0, -3, 3, -27], ![0, -1, -7, -1]],
    ![![-7, -1, -24, 1], ![1, -17, 0, -7], ![3, -3, 0, 27], ![-7, -1, 0, 1]],
    ![![-24, -3, -3, 15], ![0, 13, -11, 7], ![0, 7, 7, 13], ![0, -3, -3, 15]],
    ![![-3, -24, -3, -15], ![13, 0, -11, -7], ![7, 0, 7, -13], ![-3, 0, -3, -15]],
    ![![-5, -1, -24, 13], ![3, 15, 0, 21], ![9, -3, 0, 15], ![-5, -1, 0, 13]]]

/-- The candidate 32 rational example 10 changes data used in the quadratic-form certificates. -/
def candidate32RationalExample10Changes (i : Fin 37) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate32RationalExample10ChangesPart00
      candidate32RationalExample10ChangesPart01)
    (Fin.append
      candidate32RationalExample10ChangesPart02
      (Fin.append
        candidate32RationalExample10ChangesPart03
        candidate32RationalExample10ChangesPart04))) i

theorem candidate32RationalExample10Changes_checked :
    ∀ i : Fin 37,
      scaledMatrixTransferCheck candidate32RationalExample10Matrix
          (threeSquaresPlusMatrix 7) (candidate32RationalExample10Changes i) 24 =
        true :=
  by decide +kernel

/-- The candidate 32 rational example 10 good data used in the quadratic-form certificates. -/
def candidate32RationalExample10Good (w : Fin 7) (t : ℤ) : Bool :=
  decide
    ((w.val, t % 24) ∈
      ([(0, 1), (0, 3), (0, 5), (0, 6), (0, 9), (0, 13), (0, 14), (0, 17), (0, 19),
          (0, 21), (0, 22), (2, 2), (2, 10), (2, 15), (2, 18), (2, 23), (4, 11), (6, 7)] :
        List (ℕ × ℤ)))

theorem candidate32RationalExample10Good_periodic (w : Fin 7) (t : ℤ) :
    candidate32RationalExample10Good w (t % 24) = candidate32RationalExample10Good w t :=
  by simp only [candidate32RationalExample10Good, Int.emod_emod]

/-- The finite residue data for candidate 32 rational example 10. -/
def candidate32RationalExample10Rows (r : Fin 24) : Fin 7 :=
  (#[0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 2, 4, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2] :
        Array (Fin 7)).getD
    r.val 0

theorem candidate32RationalExample10Rows_checked :
    rationalThreeSquaresTailRowCheck 7 252 candidate32RationalExample10Rows
        candidate32RationalExample10Good =
      true :=
  by decide +kernel

end Freely290
