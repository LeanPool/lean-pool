/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeEscalation.Batch01
public import LeanPool.Freely290.OneOneThreeEscalation.Batch04

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneOneThreeTail

/-! # Positive truant-six extensions of the 113 seed with one possible missing test

The positive coefficient box has 829 raw codes and 89 signed representatives.
Every representative has a diagonal 113 tail with fourth coefficient not
divisible by nine. The finite initial witnesses cover all squarefree values
except possibly 15. An ambient form containing any such extension is therefore
universal as soon as the ambient form itself represents 15.
-/


@[expose] public section

namespace Freely290

theorem oneOneThreeUpgradeLookup02At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At04 k).1))
            (oneOneThreeUpgradeMatrix (2, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 13), (53, 13), (52, 13), (51, 13), (50, 13), (49, 13), (48, 13),
    (47, 12), (48, 12), (49, 12), (50, 12), (51, 12), (52, 12), (53, 12), (54, 12),
    (0, 0)]

theorem oneOneThreeUpgradeLookup02At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At05 k).1))
            (oneOneThreeUpgradeMatrix (2, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (73, 5), (72, 5), (71, 5), (70, 5), (69, 5), (68, 5), (67, 4),
    (68, 4), (69, 4), (70, 4), (71, 4), (72, 4), (73, 4), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup02At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At06 k).1))
            (oneOneThreeUpgradeMatrix (2, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 5), (78, 5), (77, 5), (76, 5), (75, 5), (74, 4), (75, 4),
    (76, 4), (77, 4), (78, 4), (79, 4), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup02At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At07 k).1))
            (oneOneThreeUpgradeMatrix (2, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 5), (82, 5), (81, 5), (80, 4), (81, 4),
    (82, 4), (83, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup02At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At08 k).1))
            (oneOneThreeUpgradeMatrix (2, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 7), (65, 7), (64, 7), (63, 7), (62, 6), (63, 6),
    (64, 6), (65, 6), (66, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup03At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At00 k).1))
            (oneOneThreeUpgradeMatrix (3, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 7), (60, 7), (59, 7), (58, 7), (57, 7), (56, 7), (55, 6),
    (56, 6), (57, 6), (58, 6), (59, 6), (60, 6), (61, 6), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup03At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At01 k).1))
            (oneOneThreeUpgradeMatrix (3, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 7), (53, 7), (52, 7), (51, 7), (50, 7), (49, 7), (48, 7), (47, 6),
    (48, 6), (49, 6), (50, 6), (51, 6), (52, 6), (53, 6), (54, 6), (0, 0)]

theorem oneOneThreeUpgradeLookup03At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At02 k).1))
            (oneOneThreeUpgradeMatrix (3, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(46, 7), (45, 7), (44, 7), (43, 7), (42, 7), (41, 7), (40, 7), (39, 7), (38, 6),
    (39, 6), (40, 6), (41, 6), (42, 6), (43, 6), (44, 6), (45, 6), (46, 6)]

theorem oneOneThreeUpgradeLookup03At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At03 k).1))
            (oneOneThreeUpgradeMatrix (3, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(17, 13), (16, 13), (15, 13), (14, 13), (13, 13), (12, 13), (11, 13), (10, 13),
    (9, 12), (10, 12), (11, 12), (12, 12), (13, 12), (14, 12), (15, 12), (16, 12),
    (17, 12)]

theorem oneOneThreeUpgradeLookup03At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At04 k).1))
            (oneOneThreeUpgradeMatrix (3, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(46, 5), (45, 5), (44, 5), (43, 5), (42, 5), (41, 5), (40, 5), (39, 5), (38, 4),
    (39, 4), (40, 4), (41, 4), (42, 4), (43, 4), (44, 4), (45, 4), (46, 4)]

theorem oneOneThreeUpgradeLookup03At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At05 k).1))
            (oneOneThreeUpgradeMatrix (3, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 5), (53, 5), (52, 5), (51, 5), (50, 5), (49, 5), (48, 5), (47, 4),
    (48, 4), (49, 4), (50, 4), (51, 4), (52, 4), (53, 4), (54, 4), (0, 0)]

theorem oneOneThreeUpgradeLookup03At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At06 k).1))
            (oneOneThreeUpgradeMatrix (3, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 5), (60, 5), (59, 5), (58, 5), (57, 5), (56, 5), (55, 4),
    (56, 4), (57, 4), (58, 4), (59, 4), (60, 4), (61, 4), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup03At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At07 k).1))
            (oneOneThreeUpgradeMatrix (3, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 03 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup03At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 5), (65, 5), (64, 5), (63, 5), (62, 4), (63, 4),
    (64, 4), (65, 4), (66, 4), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup03At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup03At08 k).1))
            (oneOneThreeUpgradeMatrix (3, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (37, 3), (36, 3), (35, 3), (34, 3), (33, 2), (34, 2),
    (35, 2), (36, 2), (37, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup04At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At00 k).1))
            (oneOneThreeUpgradeMatrix (4, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (32, 3), (31, 3), (30, 3), (29, 3), (28, 3), (27, 3), (26, 2),
    (27, 2), (28, 2), (29, 2), (30, 2), (31, 2), (32, 2), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup04At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At01 k).1))
            (oneOneThreeUpgradeMatrix (4, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (25, 3), (24, 3), (23, 3), (22, 3), (21, 3), (20, 3), (19, 3), (18, 2),
    (19, 2), (20, 2), (21, 2), (22, 2), (23, 2), (24, 2), (25, 2), (0, 0)]

theorem oneOneThreeUpgradeLookup04At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At02 k).1))
            (oneOneThreeUpgradeMatrix (4, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(17, 3), (16, 3), (15, 3), (14, 3), (13, 3), (12, 3), (11, 3), (10, 3), (9, 2),
    (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 2), (16, 2), (17, 2)]

theorem oneOneThreeUpgradeLookup04At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At03 k).1))
            (oneOneThreeUpgradeMatrix (4, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 0), (1, 0),
    (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)]

theorem oneOneThreeUpgradeLookup04At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At04 k).1))
            (oneOneThreeUpgradeMatrix (4, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(17, 1), (16, 1), (15, 1), (14, 1), (13, 1), (12, 1), (11, 1), (10, 1), (9, 0),
    (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0)]

theorem oneOneThreeUpgradeLookup04At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At05 k).1))
            (oneOneThreeUpgradeMatrix (4, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (25, 1), (24, 1), (23, 1), (22, 1), (21, 1), (20, 1), (19, 1), (18, 0),
    (19, 0), (20, 0), (21, 0), (22, 0), (23, 0), (24, 0), (25, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup04At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At06 k).1))
            (oneOneThreeUpgradeMatrix (4, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (32, 1), (31, 1), (30, 1), (29, 1), (28, 1), (27, 1), (26, 0),
    (27, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup04At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At07 k).1))
            (oneOneThreeUpgradeMatrix (4, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 04 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup04At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (37, 1), (36, 1), (35, 1), (34, 1), (33, 0), (34, 0),
    (35, 0), (36, 0), (37, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup04At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup04At08 k).1))
            (oneOneThreeUpgradeMatrix (4, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 3), (65, 3), (64, 3), (63, 3), (62, 2), (63, 2),
    (64, 2), (65, 2), (66, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup05At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At00 k).1))
            (oneOneThreeUpgradeMatrix (5, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 3), (60, 3), (59, 3), (58, 3), (57, 3), (56, 3), (55, 2),
    (56, 2), (57, 2), (58, 2), (59, 2), (60, 2), (61, 2), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup05At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At01 k).1))
            (oneOneThreeUpgradeMatrix (5, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 3), (53, 3), (52, 3), (51, 3), (50, 3), (49, 3), (48, 3), (47, 2),
    (48, 2), (49, 2), (50, 2), (51, 2), (52, 2), (53, 2), (54, 2), (0, 0)]

theorem oneOneThreeUpgradeLookup05At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At02 k).1))
            (oneOneThreeUpgradeMatrix (5, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(46, 3), (45, 3), (44, 3), (43, 3), (42, 3), (41, 3), (40, 3), (39, 3), (38, 2),
    (39, 2), (40, 2), (41, 2), (42, 2), (43, 2), (44, 2), (45, 2), (46, 2)]

theorem oneOneThreeUpgradeLookup05At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At03 k).1))
            (oneOneThreeUpgradeMatrix (5, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(17, 9), (16, 9), (15, 9), (14, 9), (13, 9), (12, 9), (11, 9), (10, 9), (9, 8),
    (10, 8), (11, 8), (12, 8), (13, 8), (14, 8), (15, 8), (16, 8), (17, 8)]

theorem oneOneThreeUpgradeLookup05At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At04 k).1))
            (oneOneThreeUpgradeMatrix (5, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(46, 1), (45, 1), (44, 1), (43, 1), (42, 1), (41, 1), (40, 1), (39, 1), (38, 0),
    (39, 0), (40, 0), (41, 0), (42, 0), (43, 0), (44, 0), (45, 0), (46, 0)]

theorem oneOneThreeUpgradeLookup05At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At05 k).1))
            (oneOneThreeUpgradeMatrix (5, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 1), (53, 1), (52, 1), (51, 1), (50, 1), (49, 1), (48, 1), (47, 0),
    (48, 0), (49, 0), (50, 0), (51, 0), (52, 0), (53, 0), (54, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup05At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At06 k).1))
            (oneOneThreeUpgradeMatrix (5, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 1), (60, 1), (59, 1), (58, 1), (57, 1), (56, 1), (55, 0),
    (56, 0), (57, 0), (58, 0), (59, 0), (60, 0), (61, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup05At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At07 k).1))
            (oneOneThreeUpgradeMatrix (5, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 05 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup05At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 1), (65, 1), (64, 1), (63, 1), (62, 0), (63, 0),
    (64, 0), (65, 0), (66, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup05At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup05At08 k).1))
            (oneOneThreeUpgradeMatrix (5, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 3), (82, 3), (81, 3), (80, 2), (81, 2),
    (82, 2), (83, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup06At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At00 k).1))
            (oneOneThreeUpgradeMatrix (6, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 3), (78, 3), (77, 3), (76, 3), (75, 3), (74, 2), (75, 2),
    (76, 2), (77, 2), (78, 2), (79, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup06At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At01 k).1))
            (oneOneThreeUpgradeMatrix (6, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (73, 3), (72, 3), (71, 3), (70, 3), (69, 3), (68, 3), (67, 2),
    (68, 2), (69, 2), (70, 2), (71, 2), (72, 2), (73, 2), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup06At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At02 k).1))
            (oneOneThreeUpgradeMatrix (6, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 11), (53, 11), (52, 11), (51, 11), (50, 11), (49, 11), (48, 11),
    (47, 10), (48, 10), (49, 10), (50, 10), (51, 10), (52, 10), (53, 10), (54, 10),
    (0, 0)]

theorem oneOneThreeUpgradeLookup06At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At03 k).1))
            (oneOneThreeUpgradeMatrix (6, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (25, 9), (24, 9), (23, 9), (22, 9), (21, 9), (20, 9), (19, 9), (18, 8),
    (19, 8), (20, 8), (21, 8), (22, 8), (23, 8), (24, 8), (25, 8), (0, 0)]

theorem oneOneThreeUpgradeLookup06At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At04 k).1))
            (oneOneThreeUpgradeMatrix (6, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 9), (53, 9), (52, 9), (51, 9), (50, 9), (49, 9), (48, 9), (47, 8),
    (48, 8), (49, 8), (50, 8), (51, 8), (52, 8), (53, 8), (54, 8), (0, 0)]

theorem oneOneThreeUpgradeLookup06At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At05 k).1))
            (oneOneThreeUpgradeMatrix (6, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (73, 1), (72, 1), (71, 1), (70, 1), (69, 1), (68, 1), (67, 0),
    (68, 0), (69, 0), (70, 0), (71, 0), (72, 0), (73, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup06At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At06 k).1))
            (oneOneThreeUpgradeMatrix (6, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 1), (78, 1), (77, 1), (76, 1), (75, 1), (74, 0), (75, 0),
    (76, 0), (77, 0), (78, 0), (79, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup06At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At07 k).1))
            (oneOneThreeUpgradeMatrix (6, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 06 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup06At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 1), (82, 1), (81, 1), (80, 0), (81, 0),
    (82, 0), (83, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup06At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup06At08 k).1))
            (oneOneThreeUpgradeMatrix (6, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At00 k).1))
            (oneOneThreeUpgradeMatrix (7, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (88, 3), (87, 3), (86, 3), (85, 3), (84, 2), (85, 2),
    (86, 2), (87, 2), (88, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At01 k).1))
            (oneOneThreeUpgradeMatrix (7, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 11), (78, 11), (77, 11), (76, 11), (75, 11), (74, 10),
    (75, 10), (76, 10), (77, 10), (78, 10), (79, 10), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At02 k).1))
            (oneOneThreeUpgradeMatrix (7, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 11), (60, 11), (59, 11), (58, 11), (57, 11), (56, 11), (55, 10),
    (56, 10), (57, 10), (58, 10), (59, 10), (60, 10), (61, 10), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At03 k).1))
            (oneOneThreeUpgradeMatrix (7, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (32, 9), (31, 9), (30, 9), (29, 9), (28, 9), (27, 9), (26, 8),
    (27, 8), (28, 8), (29, 8), (30, 8), (31, 8), (32, 8), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At04 k).1))
            (oneOneThreeUpgradeMatrix (7, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 9), (60, 9), (59, 9), (58, 9), (57, 9), (56, 9), (55, 8),
    (56, 8), (57, 8), (58, 8), (59, 8), (60, 8), (61, 8), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At05 k).1))
            (oneOneThreeUpgradeMatrix (7, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 9), (78, 9), (77, 9), (76, 9), (75, 9), (74, 8), (75, 8),
    (76, 8), (77, 8), (78, 8), (79, 8), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At06 k).1))
            (oneOneThreeUpgradeMatrix (7, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (88, 1), (87, 1), (86, 1), (85, 1), (84, 0), (85, 0),
    (86, 0), (87, 0), (88, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At07 k).1))
            (oneOneThreeUpgradeMatrix (7, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 07 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup07At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup07At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup07At08 k).1))
            (oneOneThreeUpgradeMatrix (7, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At00 k).1))
            (oneOneThreeUpgradeMatrix (8, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At01 k).1))
            (oneOneThreeUpgradeMatrix (8, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 11), (82, 11), (81, 11), (80, 10),
    (81, 10), (82, 10), (83, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At02 k).1))
            (oneOneThreeUpgradeMatrix (8, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 11), (65, 11), (64, 11), (63, 11), (62, 10),
    (63, 10), (64, 10), (65, 10), (66, 10), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At03 k).1))
            (oneOneThreeUpgradeMatrix (8, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (37, 9), (36, 9), (35, 9), (34, 9), (33, 8), (34, 8),
    (35, 8), (36, 8), (37, 8), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At04 k).1))
            (oneOneThreeUpgradeMatrix (8, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 9), (65, 9), (64, 9), (63, 9), (62, 8), (63, 8),
    (64, 8), (65, 8), (66, 8), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At05 k).1))
            (oneOneThreeUpgradeMatrix (8, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 9), (82, 9), (81, 9), (80, 8), (81, 8),
    (82, 8), (83, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At06 k).1))
            (oneOneThreeUpgradeMatrix (8, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At07 k).1))
            (oneOneThreeUpgradeMatrix (8, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 08 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup08At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup08At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup08At08 k).1))
            (oneOneThreeUpgradeMatrix (8, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup block 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock00 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup00At00, oneOneThreeUpgradeLookup00At01,
    oneOneThreeUpgradeLookup00At02, oneOneThreeUpgradeLookup00At03,
    oneOneThreeUpgradeLookup00At04, oneOneThreeUpgradeLookup00At05,
    oneOneThreeUpgradeLookup00At06, oneOneThreeUpgradeLookup00At07,
    oneOneThreeUpgradeLookup00At08]

/-- The one one three upgrade lookup block 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock01 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup01At00, oneOneThreeUpgradeLookup01At01,
    oneOneThreeUpgradeLookup01At02, oneOneThreeUpgradeLookup01At03,
    oneOneThreeUpgradeLookup01At04, oneOneThreeUpgradeLookup01At05,
    oneOneThreeUpgradeLookup01At06, oneOneThreeUpgradeLookup01At07,
    oneOneThreeUpgradeLookup01At08]

/-- The one one three upgrade lookup block 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock02 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup02At00, oneOneThreeUpgradeLookup02At01,
    oneOneThreeUpgradeLookup02At02, oneOneThreeUpgradeLookup02At03,
    oneOneThreeUpgradeLookup02At04, oneOneThreeUpgradeLookup02At05,
    oneOneThreeUpgradeLookup02At06, oneOneThreeUpgradeLookup02At07,
    oneOneThreeUpgradeLookup02At08]

/-- The one one three upgrade lookup block 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock03 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup03At00, oneOneThreeUpgradeLookup03At01,
    oneOneThreeUpgradeLookup03At02, oneOneThreeUpgradeLookup03At03,
    oneOneThreeUpgradeLookup03At04, oneOneThreeUpgradeLookup03At05,
    oneOneThreeUpgradeLookup03At06, oneOneThreeUpgradeLookup03At07,
    oneOneThreeUpgradeLookup03At08]

/-- The one one three upgrade lookup block 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock04 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup04At00, oneOneThreeUpgradeLookup04At01,
    oneOneThreeUpgradeLookup04At02, oneOneThreeUpgradeLookup04At03,
    oneOneThreeUpgradeLookup04At04, oneOneThreeUpgradeLookup04At05,
    oneOneThreeUpgradeLookup04At06, oneOneThreeUpgradeLookup04At07,
    oneOneThreeUpgradeLookup04At08]

/-- The one one three upgrade lookup block 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock05 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup05At00, oneOneThreeUpgradeLookup05At01,
    oneOneThreeUpgradeLookup05At02, oneOneThreeUpgradeLookup05At03,
    oneOneThreeUpgradeLookup05At04, oneOneThreeUpgradeLookup05At05,
    oneOneThreeUpgradeLookup05At06, oneOneThreeUpgradeLookup05At07,
    oneOneThreeUpgradeLookup05At08]

/-- The one one three upgrade lookup block 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock06 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup06At00, oneOneThreeUpgradeLookup06At01,
    oneOneThreeUpgradeLookup06At02, oneOneThreeUpgradeLookup06At03,
    oneOneThreeUpgradeLookup06At04, oneOneThreeUpgradeLookup06At05,
    oneOneThreeUpgradeLookup06At06, oneOneThreeUpgradeLookup06At07,
    oneOneThreeUpgradeLookup06At08]

/-- The one one three upgrade lookup block 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock07 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup07At00, oneOneThreeUpgradeLookup07At01,
    oneOneThreeUpgradeLookup07At02, oneOneThreeUpgradeLookup07At03,
    oneOneThreeUpgradeLookup07At04, oneOneThreeUpgradeLookup07At05,
    oneOneThreeUpgradeLookup07At06, oneOneThreeUpgradeLookup07At07,
    oneOneThreeUpgradeLookup07At08]

/-- The one one three upgrade lookup block 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookupBlock08 : Fin 9 → (Fin 17 → (Fin 89 × Fin 16)) :=
  ![oneOneThreeUpgradeLookup08At00, oneOneThreeUpgradeLookup08At01,
    oneOneThreeUpgradeLookup08At02, oneOneThreeUpgradeLookup08At03,
    oneOneThreeUpgradeLookup08At04, oneOneThreeUpgradeLookup08At05,
    oneOneThreeUpgradeLookup08At06, oneOneThreeUpgradeLookup08At07,
    oneOneThreeUpgradeLookup08At08]

/-- The one one three upgrade lookup table for finite certificate replay. -/
def oneOneThreeUpgradeLookup : Fin 9 → Fin 9 → Fin 17 → (Fin 89 × Fin 16) :=
  ![oneOneThreeUpgradeLookupBlock00, oneOneThreeUpgradeLookupBlock01,
    oneOneThreeUpgradeLookupBlock02, oneOneThreeUpgradeLookupBlock03,
    oneOneThreeUpgradeLookupBlock04, oneOneThreeUpgradeLookupBlock05,
    oneOneThreeUpgradeLookupBlock06, oneOneThreeUpgradeLookupBlock07,
    oneOneThreeUpgradeLookupBlock08]

theorem oneOneThreeUpgradeLookup_checked (i j : Fin 9) :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup i j k).1))
            (oneOneThreeUpgradeMatrix (i, j, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup i j k).2) =
          true :=
  by
  fin_cases i
  · fin_cases j
    · exact oneOneThreeUpgradeLookup00At00_checked
    · exact oneOneThreeUpgradeLookup00At01_checked
    · exact oneOneThreeUpgradeLookup00At02_checked
    · exact oneOneThreeUpgradeLookup00At03_checked
    · exact oneOneThreeUpgradeLookup00At04_checked
    · exact oneOneThreeUpgradeLookup00At05_checked
    · exact oneOneThreeUpgradeLookup00At06_checked
    · exact oneOneThreeUpgradeLookup00At07_checked
    · exact oneOneThreeUpgradeLookup00At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup01At00_checked
    · exact oneOneThreeUpgradeLookup01At01_checked
    · exact oneOneThreeUpgradeLookup01At02_checked
    · exact oneOneThreeUpgradeLookup01At03_checked
    · exact oneOneThreeUpgradeLookup01At04_checked
    · exact oneOneThreeUpgradeLookup01At05_checked
    · exact oneOneThreeUpgradeLookup01At06_checked
    · exact oneOneThreeUpgradeLookup01At07_checked
    · exact oneOneThreeUpgradeLookup01At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup02At00_checked
    · exact oneOneThreeUpgradeLookup02At01_checked
    · exact oneOneThreeUpgradeLookup02At02_checked
    · exact oneOneThreeUpgradeLookup02At03_checked
    · exact oneOneThreeUpgradeLookup02At04_checked
    · exact oneOneThreeUpgradeLookup02At05_checked
    · exact oneOneThreeUpgradeLookup02At06_checked
    · exact oneOneThreeUpgradeLookup02At07_checked
    · exact oneOneThreeUpgradeLookup02At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup03At00_checked
    · exact oneOneThreeUpgradeLookup03At01_checked
    · exact oneOneThreeUpgradeLookup03At02_checked
    · exact oneOneThreeUpgradeLookup03At03_checked
    · exact oneOneThreeUpgradeLookup03At04_checked
    · exact oneOneThreeUpgradeLookup03At05_checked
    · exact oneOneThreeUpgradeLookup03At06_checked
    · exact oneOneThreeUpgradeLookup03At07_checked
    · exact oneOneThreeUpgradeLookup03At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup04At00_checked
    · exact oneOneThreeUpgradeLookup04At01_checked
    · exact oneOneThreeUpgradeLookup04At02_checked
    · exact oneOneThreeUpgradeLookup04At03_checked
    · exact oneOneThreeUpgradeLookup04At04_checked
    · exact oneOneThreeUpgradeLookup04At05_checked
    · exact oneOneThreeUpgradeLookup04At06_checked
    · exact oneOneThreeUpgradeLookup04At07_checked
    · exact oneOneThreeUpgradeLookup04At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup05At00_checked
    · exact oneOneThreeUpgradeLookup05At01_checked
    · exact oneOneThreeUpgradeLookup05At02_checked
    · exact oneOneThreeUpgradeLookup05At03_checked
    · exact oneOneThreeUpgradeLookup05At04_checked
    · exact oneOneThreeUpgradeLookup05At05_checked
    · exact oneOneThreeUpgradeLookup05At06_checked
    · exact oneOneThreeUpgradeLookup05At07_checked
    · exact oneOneThreeUpgradeLookup05At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup06At00_checked
    · exact oneOneThreeUpgradeLookup06At01_checked
    · exact oneOneThreeUpgradeLookup06At02_checked
    · exact oneOneThreeUpgradeLookup06At03_checked
    · exact oneOneThreeUpgradeLookup06At04_checked
    · exact oneOneThreeUpgradeLookup06At05_checked
    · exact oneOneThreeUpgradeLookup06At06_checked
    · exact oneOneThreeUpgradeLookup06At07_checked
    · exact oneOneThreeUpgradeLookup06At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup07At00_checked
    · exact oneOneThreeUpgradeLookup07At01_checked
    · exact oneOneThreeUpgradeLookup07At02_checked
    · exact oneOneThreeUpgradeLookup07At03_checked
    · exact oneOneThreeUpgradeLookup07At04_checked
    · exact oneOneThreeUpgradeLookup07At05_checked
    · exact oneOneThreeUpgradeLookup07At06_checked
    · exact oneOneThreeUpgradeLookup07At07_checked
    · exact oneOneThreeUpgradeLookup07At08_checked
  · fin_cases j
    · exact oneOneThreeUpgradeLookup08At00_checked
    · exact oneOneThreeUpgradeLookup08At01_checked
    · exact oneOneThreeUpgradeLookup08At02_checked
    · exact oneOneThreeUpgradeLookup08At03_checked
    · exact oneOneThreeUpgradeLookup08At04_checked
    · exact oneOneThreeUpgradeLookup08At05_checked
    · exact oneOneThreeUpgradeLookup08At06_checked
    · exact oneOneThreeUpgradeLookup08At07_checked
    · exact oneOneThreeUpgradeLookup08At08_checked

/-- The only value excluded here is 15; the assertion is for positive squarefree values.
-/
theorem oneOneThreeUpgrade_represents_squarefree_of_ne_fifteen
    (c : OneOneThreeUpgradeCode) (hc : OneOneThreeUpgradeValid c) {n : ℕ} (hn : 0 < n)
    (hs : Squarefree n) (hn15 : n ≠ 15) : Represents (oneOneThreeUpgradeForm c) n :=
  by
  have h := oneOneThreeUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  exact
    (matrixChangeOfBasisCheck_represents_iff h n).mpr
      (oneOneThreeUpgradeRepresentative_represents_squarefree_of_ne_fifteen
        (oneOneThreeUpgradeLookup c.1 c.2.1 c.2.2).1 hn hs hn15)

theorem oneOneThreeUpgrade_universal_of_fifteen (c : OneOneThreeUpgradeCode)
    (hc : OneOneThreeUpgradeValid c) (h15 : Represents (oneOneThreeUpgradeForm c) 15) :
    Universal (oneOneThreeUpgradeForm c) :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases h : n = 15
  · simpa only [h] using h15
  · exact oneOneThreeUpgrade_represents_squarefree_of_ne_fifteen c hc hn hs h

variable {M : Type*} [AddCommGroup M]

/-- The ambient representation of 15 supplies the sole possible missing test. -/
theorem oneOneThreeUpgrade_universal_of_comp_and_fifteen {Q : QuadraticForm ℤ M}
    (c : OneOneThreeUpgradeCode) (hc : OneOneThreeUpgradeValid c)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M) (hf : Q.comp f = oneOneThreeUpgradeForm c)
    (h15 : Represents Q 15) : Universal Q :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases h : n = 15
  · simpa only [h] using h15
  · apply represents_of_comp f
    rw [hf]
    exact oneOneThreeUpgrade_represents_squarefree_of_ne_fifteen c hc hn hs h

end Freely290
