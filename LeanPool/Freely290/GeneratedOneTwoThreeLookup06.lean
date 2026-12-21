/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 06 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (84, 3), (83, 3), (82, 3), (81, 3),
    (80, 2), (81, 2), (82, 2), (83, 2), (84, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup06At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At00 k).1))
            (oneTwoThreeUpgradeMatrix (6, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (79, 3), (78, 3), (77, 3), (76, 3), (75, 3), (74, 3),
    (73, 2), (74, 2), (75, 2), (76, 2), (77, 2), (78, 2), (79, 2), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup06At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At01 k).1))
            (oneTwoThreeUpgradeMatrix (6, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (72, 3), (71, 3), (70, 3), (69, 3), (68, 3), (67, 3), (66, 3),
    (65, 3), (64, 2), (65, 2), (66, 2), (67, 2), (68, 2), (69, 2), (70, 2), (71, 2),
    (72, 2), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup06At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At02 k).1))
            (oneTwoThreeUpgradeMatrix (6, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (63, 3), (62, 3), (61, 3), (60, 3), (59, 3), (58, 3), (57, 3), (56, 3),
    (55, 3), (54, 2), (55, 2), (56, 2), (57, 2), (58, 2), (59, 2), (60, 2), (61, 2),
    (62, 2), (63, 2), (0, 0)]

theorem oneTwoThreeUpgradeLookup06At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At03 k).1))
            (oneTwoThreeUpgradeMatrix (6, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (53, 3), (52, 3), (51, 3), (50, 3), (49, 3), (48, 3), (47, 3), (46, 3),
    (45, 3), (44, 2), (45, 2), (46, 2), (47, 2), (48, 2), (49, 2), (50, 2), (51, 2),
    (52, 2), (53, 2), (0, 0)]

theorem oneTwoThreeUpgradeLookup06At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At04 k).1))
            (oneTwoThreeUpgradeMatrix (6, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(43, 3), (42, 3), (41, 3), (40, 3), (39, 3), (38, 3), (37, 3), (36, 3), (35, 3),
    (34, 3), (33, 2), (34, 2), (35, 2), (36, 2), (37, 2), (38, 2), (39, 2), (40, 2),
    (41, 2), (42, 2), (43, 2)]

theorem oneTwoThreeUpgradeLookup06At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At05 k).1))
            (oneTwoThreeUpgradeMatrix (6, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(32, 3), (31, 3), (30, 3), (29, 3), (28, 3), (27, 3), (26, 3), (25, 3), (24, 3),
    (23, 3), (22, 2), (23, 2), (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, 2),
    (30, 2), (31, 2), (32, 2)]

theorem oneTwoThreeUpgradeLookup06At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At06 k).1))
            (oneTwoThreeUpgradeMatrix (6, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(21, 3), (20, 3), (19, 3), (18, 3), (17, 3), (16, 3), (15, 3), (14, 3), (13, 3),
    (12, 3), (11, 2), (12, 2), (13, 2), (14, 2), (15, 2), (16, 2), (17, 2), (18, 2),
    (19, 2), (20, 2), (21, 2)]

theorem oneTwoThreeUpgradeLookup06At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At07 k).1))
            (oneTwoThreeUpgradeMatrix (6, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(10, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1),
    (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0),
    (10, 0)]

theorem oneTwoThreeUpgradeLookup06At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At08 k).1))
            (oneTwoThreeUpgradeMatrix (6, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(21, 1), (20, 1), (19, 1), (18, 1), (17, 1), (16, 1), (15, 1), (14, 1), (13, 1),
    (12, 1), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0),
    (19, 0), (20, 0), (21, 0)]

theorem oneTwoThreeUpgradeLookup06At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At09 k).1))
            (oneTwoThreeUpgradeMatrix (6, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(32, 1), (31, 1), (30, 1), (29, 1), (28, 1), (27, 1), (26, 1), (25, 1), (24, 1),
    (23, 1), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0),
    (30, 0), (31, 0), (32, 0)]

theorem oneTwoThreeUpgradeLookup06At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At10 k).1))
            (oneTwoThreeUpgradeMatrix (6, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(43, 1), (42, 1), (41, 1), (40, 1), (39, 1), (38, 1), (37, 1), (36, 1), (35, 1),
    (34, 1), (33, 0), (34, 0), (35, 0), (36, 0), (37, 0), (38, 0), (39, 0), (40, 0),
    (41, 0), (42, 0), (43, 0)]

theorem oneTwoThreeUpgradeLookup06At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At11 k).1))
            (oneTwoThreeUpgradeMatrix (6, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (53, 1), (52, 1), (51, 1), (50, 1), (49, 1), (48, 1), (47, 1), (46, 1),
    (45, 1), (44, 0), (45, 0), (46, 0), (47, 0), (48, 0), (49, 0), (50, 0), (51, 0),
    (52, 0), (53, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup06At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At12 k).1))
            (oneTwoThreeUpgradeMatrix (6, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (63, 1), (62, 1), (61, 1), (60, 1), (59, 1), (58, 1), (57, 1), (56, 1),
    (55, 1), (54, 0), (55, 0), (56, 0), (57, 0), (58, 0), (59, 0), (60, 0), (61, 0),
    (62, 0), (63, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup06At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At13 k).1))
            (oneTwoThreeUpgradeMatrix (6, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (72, 1), (71, 1), (70, 1), (69, 1), (68, 1), (67, 1), (66, 1),
    (65, 1), (64, 0), (65, 0), (66, 0), (67, 0), (68, 0), (69, 0), (70, 0), (71, 0),
    (72, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup06At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At14 k).1))
            (oneTwoThreeUpgradeMatrix (6, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (79, 1), (78, 1), (77, 1), (76, 1), (75, 1), (74, 1),
    (73, 0), (74, 0), (75, 0), (76, 0), (77, 0), (78, 0), (79, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup06At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At15 k).1))
            (oneTwoThreeUpgradeMatrix (6, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 06 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup06At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (84, 1), (83, 1), (82, 1), (81, 1),
    (80, 0), (81, 0), (82, 0), (83, 0), (84, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup06At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup06At16 k).1))
            (oneTwoThreeUpgradeMatrix (6, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup06At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock06 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup06At00, oneTwoThreeUpgradeLookup06At01,
    oneTwoThreeUpgradeLookup06At02, oneTwoThreeUpgradeLookup06At03,
    oneTwoThreeUpgradeLookup06At04, oneTwoThreeUpgradeLookup06At05,
    oneTwoThreeUpgradeLookup06At06, oneTwoThreeUpgradeLookup06At07,
    oneTwoThreeUpgradeLookup06At08, oneTwoThreeUpgradeLookup06At09,
    oneTwoThreeUpgradeLookup06At10, oneTwoThreeUpgradeLookup06At11,
    oneTwoThreeUpgradeLookup06At12, oneTwoThreeUpgradeLookup06At13,
    oneTwoThreeUpgradeLookup06At14, oneTwoThreeUpgradeLookup06At15,
    oneTwoThreeUpgradeLookup06At16]

end Freely290
