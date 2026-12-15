/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch06

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-fourteen extensions of the 112 seed

The coefficient box has 2477 positive raw codes, covered by 226 signed
representatives. Each representative has a checked `diag(1,1,2,m)` subform
with `16 ∤ m`. Only the finite initial values congruent to 14 modulo 16
need additional witnesses; the regular 112 theorem supplies the others.
-/


@[expose] public section

namespace Freely290

/-- The one one two upgrade lookup 06 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(21, 13), (20, 13), (19, 13), (18, 13), (17, 13), (16, 13), (15, 13), (14, 13),
    (13, 13), (12, 13), (11, 12), (12, 12), (13, 12), (14, 12), (15, 12), (16, 12),
    (17, 12), (18, 12), (19, 12), (20, 12), (21, 12)]

theorem oneOneTwoUpgradeLookup06At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At07 k).1))
            (oneOneTwoUpgradeMatrix (6, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(81, 5), (80, 5), (79, 5), (78, 5), (77, 5), (76, 5), (75, 5), (74, 5), (73, 5),
    (72, 5), (71, 4), (72, 4), (73, 4), (74, 4), (75, 4), (76, 4), (77, 4), (78, 4),
    (79, 4), (80, 4), (81, 4)]

theorem oneOneTwoUpgradeLookup06At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At08 k).1))
            (oneOneTwoUpgradeMatrix (6, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 5), (91, 5), (90, 5), (89, 5), (88, 5), (87, 5), (86, 5), (85, 5), (84, 5),
    (83, 5), (82, 4), (83, 4), (84, 4), (85, 4), (86, 4), (87, 4), (88, 4), (89, 4),
    (90, 4), (91, 4), (92, 4)]

theorem oneOneTwoUpgradeLookup06At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At09 k).1))
            (oneOneTwoUpgradeMatrix (6, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 5), (101, 5), (100, 5), (99, 5), (98, 5), (97, 5), (96, 5), (95, 5),
    (94, 5), (93, 4), (94, 4), (95, 4), (96, 4), (97, 4), (98, 4), (99, 4), (100, 4),
    (101, 4), (102, 4), (0, 0)]

theorem oneOneTwoUpgradeLookup06At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At10 k).1))
            (oneOneTwoUpgradeMatrix (6, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 5), (110, 5), (109, 5), (108, 5), (107, 5), (106, 5), (105, 5),
    (104, 5), (103, 4), (104, 4), (105, 4), (106, 4), (107, 4), (108, 4), (109, 4),
    (110, 4), (111, 4), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At11 k).1))
            (oneOneTwoUpgradeMatrix (6, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 5), (118, 5), (117, 5), (116, 5), (115, 5), (114, 5),
    (113, 5), (112, 4), (113, 4), (114, 4), (115, 4), (116, 4), (117, 4), (118, 4),
    (119, 4), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At12 k).1))
            (oneOneTwoUpgradeMatrix (6, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 5), (125, 5), (124, 5), (123, 5), (122, 5),
    (121, 5), (120, 4), (121, 4), (122, 4), (123, 4), (124, 4), (125, 4), (126, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At13 k).1))
            (oneOneTwoUpgradeMatrix (6, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 5), (129, 5), (128, 5),
    (127, 4), (128, 4), (129, 4), (130, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At14 k).1))
            (oneOneTwoUpgradeMatrix (6, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (70, 3), (69, 3), (68, 3),
    (67, 2), (68, 2), (69, 2), (70, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup07At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At00 k).1))
            (oneOneTwoUpgradeMatrix (7, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 3), (65, 3), (64, 3), (63, 3), (62, 3), (61, 3),
    (60, 2), (61, 2), (62, 2), (63, 2), (64, 2), (65, 2), (66, 2), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup07At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At01 k).1))
            (oneOneTwoUpgradeMatrix (7, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (59, 3), (58, 3), (57, 3), (56, 3), (55, 3), (54, 3), (53, 3),
    (52, 2), (53, 2), (54, 2), (55, 2), (56, 2), (57, 2), (58, 2), (59, 2), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup07At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At02 k).1))
            (oneOneTwoUpgradeMatrix (7, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (51, 3), (50, 3), (49, 3), (48, 3), (47, 3), (46, 3), (45, 3),
    (44, 3), (43, 2), (44, 2), (45, 2), (46, 2), (47, 2), (48, 2), (49, 2), (50, 2),
    (51, 2), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup07At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At03 k).1))
            (oneOneTwoUpgradeMatrix (7, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (42, 3), (41, 3), (40, 3), (39, 3), (38, 3), (37, 3), (36, 3), (35, 3),
    (34, 3), (33, 2), (34, 2), (35, 2), (36, 2), (37, 2), (38, 2), (39, 2), (40, 2),
    (41, 2), (42, 2), (0, 0)]

theorem oneOneTwoUpgradeLookup07At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At04 k).1))
            (oneOneTwoUpgradeMatrix (7, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(32, 3), (31, 3), (30, 3), (29, 3), (28, 3), (27, 3), (26, 3), (25, 3), (24, 3),
    (23, 3), (22, 2), (23, 2), (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, 2),
    (30, 2), (31, 2), (32, 2)]

theorem oneOneTwoUpgradeLookup07At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At05 k).1))
            (oneOneTwoUpgradeMatrix (7, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(21, 3), (20, 3), (19, 3), (18, 3), (17, 3), (16, 3), (15, 3), (14, 3), (13, 3),
    (12, 3), (11, 2), (12, 2), (13, 2), (14, 2), (15, 2), (16, 2), (17, 2), (18, 2),
    (19, 2), (20, 2), (21, 2)]

theorem oneOneTwoUpgradeLookup07At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At06 k).1))
            (oneOneTwoUpgradeMatrix (7, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(10, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1),
    (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0),
    (10, 0)]

theorem oneOneTwoUpgradeLookup07At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At07 k).1))
            (oneOneTwoUpgradeMatrix (7, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(21, 1), (20, 1), (19, 1), (18, 1), (17, 1), (16, 1), (15, 1), (14, 1), (13, 1),
    (12, 1), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0),
    (19, 0), (20, 0), (21, 0)]

theorem oneOneTwoUpgradeLookup07At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At08 k).1))
            (oneOneTwoUpgradeMatrix (7, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(32, 1), (31, 1), (30, 1), (29, 1), (28, 1), (27, 1), (26, 1), (25, 1), (24, 1),
    (23, 1), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0),
    (30, 0), (31, 0), (32, 0)]

theorem oneOneTwoUpgradeLookup07At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At09 k).1))
            (oneOneTwoUpgradeMatrix (7, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (42, 1), (41, 1), (40, 1), (39, 1), (38, 1), (37, 1), (36, 1), (35, 1),
    (34, 1), (33, 0), (34, 0), (35, 0), (36, 0), (37, 0), (38, 0), (39, 0), (40, 0),
    (41, 0), (42, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup07At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At10 k).1))
            (oneOneTwoUpgradeMatrix (7, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (51, 1), (50, 1), (49, 1), (48, 1), (47, 1), (46, 1), (45, 1),
    (44, 1), (43, 0), (44, 0), (45, 0), (46, 0), (47, 0), (48, 0), (49, 0), (50, 0),
    (51, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup07At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At11 k).1))
            (oneOneTwoUpgradeMatrix (7, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (59, 1), (58, 1), (57, 1), (56, 1), (55, 1), (54, 1), (53, 1),
    (52, 0), (53, 0), (54, 0), (55, 0), (56, 0), (57, 0), (58, 0), (59, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup07At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At12 k).1))
            (oneOneTwoUpgradeMatrix (7, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 1), (65, 1), (64, 1), (63, 1), (62, 1), (61, 1),
    (60, 0), (61, 0), (62, 0), (63, 0), (64, 0), (65, 0), (66, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup07At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At13 k).1))
            (oneOneTwoUpgradeMatrix (7, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 07 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup07At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (70, 1), (69, 1), (68, 1),
    (67, 0), (68, 0), (69, 0), (70, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup07At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup07At14 k).1))
            (oneOneTwoUpgradeMatrix (7, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup07At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 3), (129, 3), (128, 3),
    (127, 2), (128, 2), (129, 2), (130, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At00 k).1))
            (oneOneTwoUpgradeMatrix (8, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 3), (125, 3), (124, 3), (123, 3), (122, 3),
    (121, 3), (120, 2), (121, 2), (122, 2), (123, 2), (124, 2), (125, 2), (126, 2),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At01 k).1))
            (oneOneTwoUpgradeMatrix (8, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 3), (118, 3), (117, 3), (116, 3), (115, 3), (114, 3),
    (113, 3), (112, 2), (113, 2), (114, 2), (115, 2), (116, 2), (117, 2), (118, 2),
    (119, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At02 k).1))
            (oneOneTwoUpgradeMatrix (8, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 3), (110, 3), (109, 3), (108, 3), (107, 3), (106, 3), (105, 3),
    (104, 3), (103, 2), (104, 2), (105, 2), (106, 2), (107, 2), (108, 2), (109, 2),
    (110, 2), (111, 2), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At03 k).1))
            (oneOneTwoUpgradeMatrix (8, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 3), (101, 3), (100, 3), (99, 3), (98, 3), (97, 3), (96, 3), (95, 3),
    (94, 3), (93, 2), (94, 2), (95, 2), (96, 2), (97, 2), (98, 2), (99, 2), (100, 2),
    (101, 2), (102, 2), (0, 0)]

theorem oneOneTwoUpgradeLookup08At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At04 k).1))
            (oneOneTwoUpgradeMatrix (8, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 3), (91, 3), (90, 3), (89, 3), (88, 3), (87, 3), (86, 3), (85, 3), (84, 3),
    (83, 3), (82, 2), (83, 2), (84, 2), (85, 2), (86, 2), (87, 2), (88, 2), (89, 2),
    (90, 2), (91, 2), (92, 2)]

theorem oneOneTwoUpgradeLookup08At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At05 k).1))
            (oneOneTwoUpgradeMatrix (8, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(81, 3), (80, 3), (79, 3), (78, 3), (77, 3), (76, 3), (75, 3), (74, 3), (73, 3),
    (72, 3), (71, 2), (72, 2), (73, 2), (74, 2), (75, 2), (76, 2), (77, 2), (78, 2),
    (79, 2), (80, 2), (81, 2)]

theorem oneOneTwoUpgradeLookup08At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At06 k).1))
            (oneOneTwoUpgradeMatrix (8, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(21, 9), (20, 9), (19, 9), (18, 9), (17, 9), (16, 9), (15, 9), (14, 9), (13, 9),
    (12, 9), (11, 8), (12, 8), (13, 8), (14, 8), (15, 8), (16, 8), (17, 8), (18, 8),
    (19, 8), (20, 8), (21, 8)]

theorem oneOneTwoUpgradeLookup08At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At07 k).1))
            (oneOneTwoUpgradeMatrix (8, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(81, 1), (80, 1), (79, 1), (78, 1), (77, 1), (76, 1), (75, 1), (74, 1), (73, 1),
    (72, 1), (71, 0), (72, 0), (73, 0), (74, 0), (75, 0), (76, 0), (77, 0), (78, 0),
    (79, 0), (80, 0), (81, 0)]

theorem oneOneTwoUpgradeLookup08At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At08 k).1))
            (oneOneTwoUpgradeMatrix (8, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 1), (91, 1), (90, 1), (89, 1), (88, 1), (87, 1), (86, 1), (85, 1), (84, 1),
    (83, 1), (82, 0), (83, 0), (84, 0), (85, 0), (86, 0), (87, 0), (88, 0), (89, 0),
    (90, 0), (91, 0), (92, 0)]

theorem oneOneTwoUpgradeLookup08At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At09 k).1))
            (oneOneTwoUpgradeMatrix (8, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 1), (101, 1), (100, 1), (99, 1), (98, 1), (97, 1), (96, 1), (95, 1),
    (94, 1), (93, 0), (94, 0), (95, 0), (96, 0), (97, 0), (98, 0), (99, 0), (100, 0),
    (101, 0), (102, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At10 k).1))
            (oneOneTwoUpgradeMatrix (8, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 1), (110, 1), (109, 1), (108, 1), (107, 1), (106, 1), (105, 1),
    (104, 1), (103, 0), (104, 0), (105, 0), (106, 0), (107, 0), (108, 0), (109, 0),
    (110, 0), (111, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At11 k).1))
            (oneOneTwoUpgradeMatrix (8, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (114, 1),
    (113, 1), (112, 0), (113, 0), (114, 0), (115, 0), (116, 0), (117, 0), (118, 0),
    (119, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At12 k).1))
            (oneOneTwoUpgradeMatrix (8, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 1), (125, 1), (124, 1), (123, 1), (122, 1),
    (121, 1), (120, 0), (121, 0), (122, 0), (123, 0), (124, 0), (125, 0), (126, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At13 k).1))
            (oneOneTwoUpgradeMatrix (8, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 08 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup08At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 1), (129, 1), (128, 1),
    (127, 0), (128, 0), (129, 0), (130, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup08At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup08At14 k).1))
            (oneOneTwoUpgradeMatrix (8, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup08At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 3), (175, 3),
    (174, 2), (175, 2), (176, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup09At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At00 k).1))
            (oneOneTwoUpgradeMatrix (9, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 3), (172, 3), (171, 3), (170, 3),
    (169, 3), (168, 2), (169, 2), (170, 2), (171, 2), (172, 2), (173, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At01 k).1))
            (oneOneTwoUpgradeMatrix (9, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 3), (166, 3), (165, 3), (164, 3), (163, 3), (162, 3),
    (161, 3), (160, 2), (161, 2), (162, 2), (163, 2), (164, 2), (165, 2), (166, 2),
    (167, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At02 k).1))
            (oneOneTwoUpgradeMatrix (9, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 3), (158, 3), (157, 3), (156, 3), (155, 3), (154, 3), (153, 3),
    (152, 3), (151, 2), (152, 2), (153, 2), (154, 2), (155, 2), (156, 2), (157, 2),
    (158, 2), (159, 2), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At03 k).1))
            (oneOneTwoUpgradeMatrix (9, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 3), (149, 3), (148, 3), (147, 3), (146, 3), (145, 3), (144, 3),
    (143, 3), (142, 3), (141, 2), (142, 2), (143, 2), (144, 2), (145, 2), (146, 2),
    (147, 2), (148, 2), (149, 2), (150, 2), (0, 0)]

theorem oneOneTwoUpgradeLookup09At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At04 k).1))
            (oneOneTwoUpgradeMatrix (9, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (140, 3), (139, 3), (138, 3), (137, 3), (136, 3), (135, 3), (134, 3),
    (133, 3), (132, 3), (131, 2), (132, 2), (133, 2), (134, 2), (135, 2), (136, 2),
    (137, 2), (138, 2), (139, 2), (140, 2), (0, 0)]

theorem oneOneTwoUpgradeLookup09At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At05 k).1))
            (oneOneTwoUpgradeMatrix (9, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 11), (91, 11), (90, 11), (89, 11), (88, 11), (87, 11), (86, 11), (85, 11),
    (84, 11), (83, 11), (82, 10), (83, 10), (84, 10), (85, 10), (86, 10), (87, 10),
    (88, 10), (89, 10), (90, 10), (91, 10), (92, 10)]

theorem oneOneTwoUpgradeLookup09At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At06 k).1))
            (oneOneTwoUpgradeMatrix (9, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(32, 9), (31, 9), (30, 9), (29, 9), (28, 9), (27, 9), (26, 9), (25, 9), (24, 9),
    (23, 9), (22, 8), (23, 8), (24, 8), (25, 8), (26, 8), (27, 8), (28, 8), (29, 8),
    (30, 8), (31, 8), (32, 8)]

theorem oneOneTwoUpgradeLookup09At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At07 k).1))
            (oneOneTwoUpgradeMatrix (9, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 9), (91, 9), (90, 9), (89, 9), (88, 9), (87, 9), (86, 9), (85, 9), (84, 9),
    (83, 9), (82, 8), (83, 8), (84, 8), (85, 8), (86, 8), (87, 8), (88, 8), (89, 8),
    (90, 8), (91, 8), (92, 8)]

theorem oneOneTwoUpgradeLookup09At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At08 k).1))
            (oneOneTwoUpgradeMatrix (9, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (140, 1), (139, 1), (138, 1), (137, 1), (136, 1), (135, 1), (134, 1),
    (133, 1), (132, 1), (131, 0), (132, 0), (133, 0), (134, 0), (135, 0), (136, 0),
    (137, 0), (138, 0), (139, 0), (140, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At09 k).1))
            (oneOneTwoUpgradeMatrix (9, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 1), (149, 1), (148, 1), (147, 1), (146, 1), (145, 1), (144, 1),
    (143, 1), (142, 1), (141, 0), (142, 0), (143, 0), (144, 0), (145, 0), (146, 0),
    (147, 0), (148, 0), (149, 0), (150, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At10 k).1))
            (oneOneTwoUpgradeMatrix (9, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 1), (158, 1), (157, 1), (156, 1), (155, 1), (154, 1), (153, 1),
    (152, 1), (151, 0), (152, 0), (153, 0), (154, 0), (155, 0), (156, 0), (157, 0),
    (158, 0), (159, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At11 k).1))
            (oneOneTwoUpgradeMatrix (9, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 1), (166, 1), (165, 1), (164, 1), (163, 1), (162, 1),
    (161, 1), (160, 0), (161, 0), (162, 0), (163, 0), (164, 0), (165, 0), (166, 0),
    (167, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At12 k).1))
            (oneOneTwoUpgradeMatrix (9, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 1), (172, 1), (171, 1), (170, 1),
    (169, 1), (168, 0), (169, 0), (170, 0), (171, 0), (172, 0), (173, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup09At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At13 k).1))
            (oneOneTwoUpgradeMatrix (9, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 09 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup09At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 1), (175, 1),
    (174, 0), (175, 0), (176, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup09At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup09At14 k).1))
            (oneOneTwoUpgradeMatrix (9, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup09At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup10At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At00 k).1))
            (oneOneTwoUpgradeMatrix (10, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 3), (204, 3), (203, 3),
    (202, 3), (201, 2), (202, 2), (203, 2), (204, 2), (205, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At01 k).1))
            (oneOneTwoUpgradeMatrix (10, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 3), (199, 3), (198, 3), (197, 3), (196, 3),
    (195, 3), (194, 2), (195, 2), (196, 2), (197, 2), (198, 2), (199, 2), (200, 2),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At02 k).1))
            (oneOneTwoUpgradeMatrix (10, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 3), (192, 3), (191, 3), (190, 3), (189, 3), (188, 3),
    (187, 3), (186, 2), (187, 2), (188, 2), (189, 2), (190, 2), (191, 2), (192, 2),
    (193, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At03 k).1))
            (oneOneTwoUpgradeMatrix (10, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (185, 3), (184, 3), (183, 3), (182, 3), (181, 3), (180, 3), (179, 3),
    (178, 3), (177, 2), (178, 2), (179, 2), (180, 2), (181, 2), (182, 2), (183, 2),
    (184, 2), (185, 2), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At04 k).1))
            (oneOneTwoUpgradeMatrix (10, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 11), (149, 11), (148, 11), (147, 11), (146, 11), (145, 11), (144, 11),
    (143, 11), (142, 11), (141, 10), (142, 10), (143, 10), (144, 10), (145, 10),
    (146, 10), (147, 10), (148, 10), (149, 10), (150, 10), (0, 0)]

theorem oneOneTwoUpgradeLookup10At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At05 k).1))
            (oneOneTwoUpgradeMatrix (10, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 11), (101, 11), (100, 11), (99, 11), (98, 11), (97, 11), (96, 11),
    (95, 11), (94, 11), (93, 10), (94, 10), (95, 10), (96, 10), (97, 10), (98, 10),
    (99, 10), (100, 10), (101, 10), (102, 10), (0, 0)]

theorem oneOneTwoUpgradeLookup10At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At06 k).1))
            (oneOneTwoUpgradeMatrix (10, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (42, 9), (41, 9), (40, 9), (39, 9), (38, 9), (37, 9), (36, 9), (35, 9),
    (34, 9), (33, 8), (34, 8), (35, 8), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8),
    (41, 8), (42, 8), (0, 0)]

theorem oneOneTwoUpgradeLookup10At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At07 k).1))
            (oneOneTwoUpgradeMatrix (10, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 9), (101, 9), (100, 9), (99, 9), (98, 9), (97, 9), (96, 9), (95, 9),
    (94, 9), (93, 8), (94, 8), (95, 8), (96, 8), (97, 8), (98, 8), (99, 8), (100, 8),
    (101, 8), (102, 8), (0, 0)]

theorem oneOneTwoUpgradeLookup10At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At08 k).1))
            (oneOneTwoUpgradeMatrix (10, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 9), (149, 9), (148, 9), (147, 9), (146, 9), (145, 9), (144, 9),
    (143, 9), (142, 9), (141, 8), (142, 8), (143, 8), (144, 8), (145, 8), (146, 8),
    (147, 8), (148, 8), (149, 8), (150, 8), (0, 0)]

theorem oneOneTwoUpgradeLookup10At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At09 k).1))
            (oneOneTwoUpgradeMatrix (10, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (185, 1), (184, 1), (183, 1), (182, 1), (181, 1), (180, 1), (179, 1),
    (178, 1), (177, 0), (178, 0), (179, 0), (180, 0), (181, 0), (182, 0), (183, 0),
    (184, 0), (185, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At10 k).1))
            (oneOneTwoUpgradeMatrix (10, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 1), (192, 1), (191, 1), (190, 1), (189, 1), (188, 1),
    (187, 1), (186, 0), (187, 0), (188, 0), (189, 0), (190, 0), (191, 0), (192, 0),
    (193, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At11 k).1))
            (oneOneTwoUpgradeMatrix (10, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 1), (199, 1), (198, 1), (197, 1), (196, 1),
    (195, 1), (194, 0), (195, 0), (196, 0), (197, 0), (198, 0), (199, 0), (200, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At12 k).1))
            (oneOneTwoUpgradeMatrix (10, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 1), (204, 1), (203, 1),
    (202, 1), (201, 0), (202, 0), (203, 0), (204, 0), (205, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup10At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At13 k).1))
            (oneOneTwoUpgradeMatrix (10, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 10 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup10At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup10At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup10At14 k).1))
            (oneOneTwoUpgradeMatrix (10, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup10At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup11At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At00 k).1))
            (oneOneTwoUpgradeMatrix (11, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 3), (220, 3),
    (219, 2), (220, 2), (221, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup11At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At01 k).1))
            (oneOneTwoUpgradeMatrix (11, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 3), (217, 3), (216, 3), (215, 3),
    (214, 3), (213, 2), (214, 2), (215, 2), (216, 2), (217, 2), (218, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At02 k).1))
            (oneOneTwoUpgradeMatrix (11, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (212, 3), (211, 3), (210, 3), (209, 3), (208, 3),
    (207, 3), (206, 2), (207, 2), (208, 2), (209, 2), (210, 2), (211, 2), (212, 2),
    (0, 0), (0, 0), (0, 0), (0, 0)]

end Freely290
