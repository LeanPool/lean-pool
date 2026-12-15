/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryNeighborPeriodic

/-! # Candidate 25 prime rational 281 core

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 25 prime rational 281 computation. -/
def candidate25PrimeRational281Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -8], ![0, 2, -3, -3], ![0, 0, 5, 12], ![0, 0, 0, 29]]

/-- The integral matrix for the candidate 25 prime rational 281 piece 00 computation. -/
def candidate25PrimeRational281Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -8], ![0, 2, -3, -3], ![0, 0, 5, 12], ![0, 0, 0, 29]]

/-- The candidate 25 prime rational 281 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate25PrimeRational281Piece00Changes (i : Fin 20) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![2, 26, -54, -242], ![2, -6, -6, 302], ![-2, -10, 6, -142], ![-2, 6, -10, 50]],
          ![![2, 26, -54, 242], ![2, -6, -6, -302], ![-2, -10, 6, 142],
            ![-2, 6, -10, -50]],
          ![![2, -28, 54, -242], ![2, -12, 6, 302], ![-2, -4, -6, -142],
            ![-2, -4, 10, 50]],
          ![![2, -28, 54, 242], ![2, -12, 6, -302], ![-2, -4, -6, 142],
            ![-2, -4, 10, -50]],
          ![![8, 0, 32, -136], ![6, 16, -20, 90], ![6, 0, -4, 282], ![2, 0, 4, -162]],
          ![![8, 0, 32, 136], ![6, 16, -20, -90], ![6, 0, -4, -282], ![2, 0, 4, 162]],
          ![![2, 28, -54, -242], ![2, 12, -6, 302], ![-2, 4, 6, -142], ![-2, 4, -10, 50]],
          ![![2, 28, -54, 242], ![2, 12, -6, -302], ![-2, 4, 6, 142], ![-2, 4, -10, -50]],
          ![![2, -26, 54, -242], ![2, 6, 6, 302], ![-2, 10, -6, -142], ![-2, -6, 10, 50]],
          ![![2, -26, 54, 242], ![2, 6, 6, -302], ![-2, 10, -6, 142], ![-2, -6, 10, -50]],
          ![![2, 12, 16, -242], ![-8, 0, 0, -440], ![-2, -12, 16, -142], ![-2, 4, 0, 50]],
          ![![2, 12, 16, 242], ![-8, 0, 0, 440], ![-2, -12, 16, 142], ![-2, 4, 0, -50]],
          ![![8, 32, -32, -136], ![6, -4, 20, 90], ![6, -4, 4, 282], ![2, 4, -4, -162]],
          ![![8, 32, -32, 136], ![6, -4, 20, -90], ![6, -4, 4, -282], ![2, 4, -4, 162]],
          ![![2, 15, 11, -242], ![2, 15, -21, 302], ![-2, 9, -19, -142], ![-2, 1, 5, 50]],
          ![![2, 15, 11, 242], ![2, 15, -21, -302], ![-2, 9, -19, 142], ![-2, 1, 5, -50]],
          ![![2, 26, -11, -242], ![2, -6, 21, 302], ![-2, -10, 19, -142],
            ![-2, 6, -5, 50]],
          ![![2, 26, -11, 242], ![2, -6, 21, -302], ![-2, -10, 19, 142],
            ![-2, 6, -5, -50]],
          ![![2, -15, -11, -242], ![2, -15, 21, 302], ![-2, -9, 19, -142],
            ![-2, -1, -5, 50]],
          ![![2, -15, -11, 242], ![2, -15, 21, -302], ![-2, -9, 19, 142],
            ![-2, -1, -5, -50]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate25PrimeRational281Piece00Changes_checked :
    ∀ i : Fin 20,
      scaledMatrixTransferCheck candidate25PrimeRational281Piece00Matrix
          (scaledTernaryPlusMatrix (oneTwoFiveNeighborTwentyNineMatrix) 1 1855)
          (candidate25PrimeRational281Piece00Changes i) 16 =
        true :=
  by decide +kernel

/-- The candidate 25 prime rational 281 piece 00 good data used in the quadratic-form certificates.
-/
def candidate25PrimeRational281Piece00Good (w : Fin 16) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 16) ∈
      ([(1, 5), (1, 6), (1, 9), (1, 14), (2, 1), (2, 2), (2, 3), (2, 6), (2, 7), (2, 9),
          (2, 10), (2, 11), (2, 14), (2, 15), (3, 13), (5, 1), (5, 6), (5, 13), (5, 14),
          (6, 1), (6, 2), (6, 3), (6, 7), (6, 10), (6, 11), (6, 15), (7, 5), (10, 2),
          (10, 3), (10, 7), (10, 9), (10, 10), (10, 11), (10, 15), (11, 13), (15, 5)] :
        List (ℕ × ℤ)))

theorem candidate25PrimeRational281Piece00Good_periodic (w : Fin 16) (n : ℤ) :
    candidate25PrimeRational281Piece00Good w (n % 16) =
      candidate25PrimeRational281Piece00Good w n :=
  by simp only [candidate25PrimeRational281Piece00Good, Int.emod_emod]

end Freely290
