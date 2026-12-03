/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryNeighborPeriodic

/-! # Candidate 23 prime rational 644 core

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 23 prime rational 644 computation. -/
def candidate23PrimeRational644Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -1, -8], ![0, 0, 5, 3], ![0, 0, 0, 31]]

/-- The integral matrix for the candidate 23 prime rational 644 piece 00 computation. -/
def candidate23PrimeRational644Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -1, -8], ![0, 0, 5, 3], ![0, 0, 0, 31]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate23PrimeRational644Piece00ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 6, 8, -115], ![1, 2, 10, 79], ![-4, 3, 4, -19], ![1, 2, -1, 13]],
    ![![3, 6, -17, 115], ![1, 2, -13, -79], ![-4, 3, -3, 19], ![1, 2, -2, -13]],
    ![![6, 3, 8, 115], ![2, 1, 10, -79], ![3, -4, 4, 19], ![2, 1, -1, -13]],
    ![![6, 3, -17, -115], ![2, 1, -13, 79], ![3, -4, -3, -19], ![2, 1, -2, 13]],
    ![![3, -6, -5, -151], ![1, -2, 13, -65], ![-4, -3, 3, -37], ![1, -2, 2, 1]],
    ![![6, -3, -8, 151], ![2, -1, 12, 65], ![3, 4, -4, 37], ![2, -1, 1, -1]],
    ![![3, -6, 8, 151], ![1, -2, -12, 65], ![-4, -3, 4, 37], ![1, -2, -1, -1]],
    ![![6, -3, 5, -151], ![2, -1, -13, -65], ![3, 4, -3, -37], ![2, -1, -2, 1]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate23PrimeRational644Piece00ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 6, 2, -151], ![1, 2, -14, -65], ![-4, 3, 1, -37], ![1, 2, -3, 1]],
    ![![6, 3, 2, 151], ![2, 1, -14, 65], ![3, -4, 1, 37], ![2, 1, -3, -1]],
    ![![3, -6, -11, -115], ![1, -2, -11, 79], ![-4, -3, 0, -19], ![1, -2, 0, 13]],
    ![![3, -6, 14, 115], ![1, -2, 12, -79], ![-4, -3, 7, 19], ![1, -2, 1, -13]],
    ![![6, -3, 11, -115], ![2, -1, 11, 79], ![3, 4, 0, -19], ![2, -1, 0, 13]],
    ![![6, -3, -14, 115], ![2, -1, -12, -79], ![3, 4, -7, 19], ![2, -1, -1, -13]],
    ![![3, 6, -11, 151], ![1, 2, 11, 65], ![-4, 3, 0, 37], ![1, 2, 0, -1]],
    ![![6, 3, -11, -151], ![2, 1, 11, -65], ![3, -4, 0, -37], ![2, 1, 0, 1]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate23PrimeRational644Piece00ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![11, 6, -8, -53], ![0, 2, 12, -58], ![0, 3, -4, -65], ![0, 2, 1, 8]],
    ![![11, 6, -9, 53], ![0, 2, -14, 58], ![0, 3, 1, 65], ![0, 2, -3, -8]],
    ![![6, 11, -3, -17], ![2, 0, 10, 86], ![3, 0, 4, -47], ![2, 0, -1, 20]],
    ![![6, 3, 2, -151], ![2, 1, -14, -65], ![3, -4, 1, -37], ![2, 1, -3, 1]],
    ![![6, -3, -8, -151], ![2, -1, 12, -65], ![3, 4, -4, -37], ![2, -1, 1, 1]],
    ![![6, -3, 5, 151], ![2, -1, -13, 65], ![3, 4, -3, 37], ![2, -1, -2, -1]],
    ![![6, 3, -11, 151], ![2, 1, 11, 65], ![3, -4, 0, 37], ![2, 1, 0, -1]],
    ![![3, -6, -5, 151], ![1, -2, 13, 65], ![-4, -3, 3, 37], ![1, -2, 2, -1]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate23PrimeRational644Piece00ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 6, 2, 151], ![1, 2, -14, 65], ![-4, 3, 1, 37], ![1, 2, -3, -1]],
    ![![3, -6, 8, -151], ![1, -2, -12, -65], ![-4, -3, 4, -37], ![1, -2, -1, 1]],
    ![![3, 6, -11, -151], ![1, 2, 11, -65], ![-4, 3, 0, -37], ![1, 2, 0, 1]],
    ![![8, 1, 10, -67], ![4, 6, -2, 82], ![-1, 4, 3, -37], ![0, 0, 3, 22]],
    ![![1, 8, 10, 67], ![6, 4, -2, -82], ![4, -1, 3, 37], ![0, 0, 3, -22]],
    ![![1, -8, -9, -95], ![6, -4, 6, -58], ![4, 1, -8, -23], ![0, 0, 1, -34]],
    ![![8, -1, 9, -95], ![4, -6, -6, -58], ![-1, -4, 8, -23], ![0, 0, -1, -34]],
    ![![4, -4, 13, -122], ![-4, -7, 2, -61], ![-2, 2, 2, -68], ![1, -1, -2, -22]]]

/-- The change-of-basis matrices at indices 32 through 39. -/
def candidate23PrimeRational644Piece00ChangesPart04 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![4, 4, 3, -158], ![-4, 7, 6, 5], ![-2, -2, 8, -44], ![1, 1, 2, 8]],
    ![![6, 11, -3, 17], ![2, 0, 10, -86], ![3, 0, 4, 47], ![2, 0, -1, -20]],
    ![![11, 6, -3, 17], ![0, 2, 10, -86], ![0, 3, 4, 47], ![0, 2, -1, -20]],
    ![![11, 6, -8, 53], ![0, 2, 12, 58], ![0, 3, -4, 65], ![0, 2, 1, -8]],
    ![![11, 6, -9, -53], ![0, 2, -14, -58], ![0, 3, 1, -65], ![0, 2, -3, 8]],
    ![![1, -8, -11, -67], ![6, -4, -4, 82], ![4, 1, -7, -37], ![0, 0, -3, 22]],
    ![![6, 11, -8, 53], ![2, 0, 12, 58], ![3, 0, -4, 65], ![2, 0, 1, -8]],
    ![![3, 5, 7, -136], ![0, -7, 5, -89], ![-3, 2, -1, -61], ![-1, -1, 4, -8]]]

/-- The change-of-basis matrices at indices 40 through 47. -/
def candidate23PrimeRational644Piece00ChangesPart05 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 5, 7, 136], ![0, -7, 5, 89], ![-3, 2, -1, 61], ![-1, -1, 4, 8]],
    ![![1, 3, 5, -172], ![-4, -5, 15, -23], ![4, 0, 4, -16], ![0, -2, 1, -20]],
    ![![1, -8, -11, 67], ![6, -4, -4, -82], ![4, 1, -7, 37], ![0, 0, -3, -22]],
    ![![3, 7, 6, -116], ![3, -6, 11, -37], ![3, 0, -4, -65], ![2, 0, 1, 8]],
    ![![3, 7, -16, -116], ![3, -6, -8, -37], ![3, 0, 1, -65], ![2, 0, -3, 8]],
    ![![3, 7, -16, 116], ![3, -6, -8, 37], ![3, 0, 1, 65], ![2, 0, -3, -8]],
    ![![4, 12, -3, -10], ![7, 0, -5, -89], ![-2, 3, 1, -61], ![1, 1, -4, -8]],
    ![![4, 12, -3, 10], ![7, 0, -5, 89], ![-2, 3, 1, 61], ![1, 1, -4, 8]]]

/-- The candidate 23 prime rational 644 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate23PrimeRational644Piece00Changes (i : Fin 48) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate23PrimeRational644Piece00ChangesPart00
      (Fin.append
        candidate23PrimeRational644Piece00ChangesPart01
        candidate23PrimeRational644Piece00ChangesPart02))
    (Fin.append
      candidate23PrimeRational644Piece00ChangesPart03
      (Fin.append
        candidate23PrimeRational644Piece00ChangesPart04
        candidate23PrimeRational644Piece00ChangesPart05))) i

theorem candidate23PrimeRational644Piece00Changes_checked :
    ∀ i : Fin 48,
      scaledMatrixTransferCheck candidate23PrimeRational644Piece00Matrix
          (scaledTernaryPlusMatrix (oneOneFiveNeighborMatrix) 1 210)
          (candidate23PrimeRational644Piece00Changes i) 11 =
        true :=
  by decide +kernel

/-- The candidate 23 prime rational 644 piece 00 good data used in the quadratic-form certificates.
-/
def candidate23PrimeRational644Piece00Good (w : Fin 23) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 11) ∈
      ([(0, 0), (0, 2), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (2, 2), (2, 6), (2, 7),
          (2, 8), (2, 9), (2, 10), (3, 1), (4, 3), (5, 4), (6, 4), (8, 1), (10, 5),
          (12, 5), (14, 1), (16, 4), (18, 3), (20, 9), (22, 0)] :
        List (ℕ × ℤ)))

theorem candidate23PrimeRational644Piece00Good_periodic (w : Fin 23) (n : ℤ) :
    candidate23PrimeRational644Piece00Good w (n % 11) =
      candidate23PrimeRational644Piece00Good w n :=
  by simp only [candidate23PrimeRational644Piece00Good, Int.emod_emod]

end Freely290
