/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoTwoEscalation.Batch01
public import LeanPool.Freely290.OneTwoTwoEscalation.Batch04

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-seven extensions of the 122 seed

Most representatives contain a diagonal 122 tail whose fourth coefficient
is not divisible by eight. The remaining representatives use an integral
coset of three squares. Both arguments give infinite tails, and the finite
initial witnesses below are checked separately in the kernel.
-/


@[expose] public section

namespace Freely290

theorem oneTwoTwoUpgradeLookup03At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At07 k).1))
            (oneTwoTwoUpgradeMatrix (3, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (70, 5), (69, 5), (68, 5), (67, 5), (66, 5), (65, 5), (59, 12), (65, 4),
    (66, 4), (67, 4), (68, 4), (69, 4), (70, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At08 k).1))
            (oneTwoTwoUpgradeMatrix (3, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (75, 5), (74, 5), (73, 5), (72, 5), (71, 5), (66, 13), (60, 12), (66, 12),
    (71, 4), (72, 4), (73, 4), (74, 4), (75, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At09 k).1))
            (oneTwoTwoUpgradeMatrix (3, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (79, 5), (78, 5), (77, 5), (76, 5), (72, 13), (67, 13), (61, 12), (67, 12),
    (72, 12), (76, 4), (77, 4), (78, 4), (79, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At10 k).1))
            (oneTwoTwoUpgradeMatrix (3, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (81, 5), (80, 5), (77, 13), (73, 13), (68, 13), (62, 12), (68, 12),
    (73, 12), (77, 12), (80, 4), (81, 4), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At11 k).1))
            (oneTwoTwoUpgradeMatrix (3, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (81, 13), (78, 13), (74, 13), (69, 13), (63, 12), (69, 12),
    (74, 12), (78, 12), (81, 12), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At12 k).1))
            (oneTwoTwoUpgradeMatrix (3, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (79, 13), (75, 13), (70, 13), (64, 12), (70, 12),
    (75, 12), (79, 12), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At13 k).1))
            (oneTwoTwoUpgradeMatrix (3, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At14 k).1))
            (oneTwoTwoUpgradeMatrix (3, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 15), (43, 15), (36, 14), (43, 14),
    (49, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At00 k).1))
            (oneTwoTwoUpgradeMatrix (4, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (56, 15), (53, 15), (48, 15), (42, 15), (35, 14), (42, 14),
    (48, 14), (53, 14), (56, 14), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At01 k).1))
            (oneTwoTwoUpgradeMatrix (4, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (57, 7), (55, 15), (52, 15), (47, 15), (41, 15), (34, 14), (41, 14),
    (47, 14), (52, 14), (55, 14), (57, 6), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At02 k).1))
            (oneTwoTwoUpgradeMatrix (4, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (56, 7), (55, 7), (54, 7), (51, 15), (46, 15), (40, 15), (33, 14), (40, 14),
    (46, 14), (51, 14), (54, 6), (55, 6), (56, 6), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At03 k).1))
            (oneTwoTwoUpgradeMatrix (4, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (53, 7), (52, 7), (51, 7), (50, 7), (45, 15), (39, 15), (32, 14), (39, 14),
    (45, 14), (50, 6), (51, 6), (52, 6), (53, 6), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At04 k).1))
            (oneTwoTwoUpgradeMatrix (4, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(49, 7), (48, 7), (47, 7), (46, 7), (45, 7), (44, 7), (38, 15), (31, 14), (38, 14),
    (44, 6), (45, 6), (46, 6), (47, 6), (48, 6), (49, 6)]

theorem oneTwoTwoUpgradeLookup04At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At05 k).1))
            (oneTwoTwoUpgradeMatrix (4, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(43, 7), (42, 7), (41, 7), (40, 7), (39, 7), (38, 7), (37, 7), (30, 14), (37, 6),
    (38, 6), (39, 6), (40, 6), (41, 6), (42, 6), (43, 6)]

theorem oneTwoTwoUpgradeLookup04At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At06 k).1))
            (oneTwoTwoUpgradeMatrix (4, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(36, 5), (35, 5), (34, 5), (33, 5), (32, 5), (31, 5), (30, 5), (29, 4), (30, 4),
    (31, 4), (32, 4), (33, 4), (34, 4), (35, 4), (36, 4)]

theorem oneTwoTwoUpgradeLookup04At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At07 k).1))
            (oneTwoTwoUpgradeMatrix (4, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(43, 5), (42, 5), (41, 5), (40, 5), (39, 5), (38, 5), (37, 5), (30, 12), (37, 4),
    (38, 4), (39, 4), (40, 4), (41, 4), (42, 4), (43, 4)]

theorem oneTwoTwoUpgradeLookup04At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At08 k).1))
            (oneTwoTwoUpgradeMatrix (4, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(49, 5), (48, 5), (47, 5), (46, 5), (45, 5), (44, 5), (38, 13), (31, 12), (38, 12),
    (44, 4), (45, 4), (46, 4), (47, 4), (48, 4), (49, 4)]

theorem oneTwoTwoUpgradeLookup04At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At09 k).1))
            (oneTwoTwoUpgradeMatrix (4, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (53, 5), (52, 5), (51, 5), (50, 5), (45, 13), (39, 13), (32, 12), (39, 12),
    (45, 12), (50, 4), (51, 4), (52, 4), (53, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At10 k).1))
            (oneTwoTwoUpgradeMatrix (4, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (56, 5), (55, 5), (54, 5), (51, 13), (46, 13), (40, 13), (33, 12), (40, 12),
    (46, 12), (51, 12), (54, 4), (55, 4), (56, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At11 k).1))
            (oneTwoTwoUpgradeMatrix (4, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (57, 5), (55, 13), (52, 13), (47, 13), (41, 13), (34, 12), (41, 12),
    (47, 12), (52, 12), (55, 12), (57, 4), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At12 k).1))
            (oneTwoTwoUpgradeMatrix (4, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (56, 13), (53, 13), (48, 13), (42, 13), (35, 12), (42, 12),
    (48, 12), (53, 12), (56, 12), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At13 k).1))
            (oneTwoTwoUpgradeMatrix (4, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 04 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup04At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 13), (43, 13), (36, 12), (43, 12),
    (49, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup04At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (4, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup04At14 k).1))
            (oneTwoTwoUpgradeMatrix (4, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup04At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 11), (14, 11), (7, 10), (14, 10),
    (20, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At00 k).1))
            (oneTwoTwoUpgradeMatrix (5, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (27, 11), (24, 11), (19, 11), (13, 11), (6, 10), (13, 10),
    (19, 10), (24, 10), (27, 10), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At01 k).1))
            (oneTwoTwoUpgradeMatrix (5, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (28, 3), (26, 11), (23, 11), (18, 11), (12, 11), (5, 10), (12, 10),
    (18, 10), (23, 10), (26, 10), (28, 2), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At02 k).1))
            (oneTwoTwoUpgradeMatrix (5, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (27, 3), (26, 3), (25, 3), (22, 11), (17, 11), (11, 11), (4, 10), (11, 10),
    (17, 10), (22, 10), (25, 2), (26, 2), (27, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At03 k).1))
            (oneTwoTwoUpgradeMatrix (5, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (24, 3), (23, 3), (22, 3), (21, 3), (16, 11), (10, 11), (3, 10), (10, 10),
    (16, 10), (21, 2), (22, 2), (23, 2), (24, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At04 k).1))
            (oneTwoTwoUpgradeMatrix (5, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(20, 3), (19, 3), (18, 3), (17, 3), (16, 3), (15, 3), (9, 11), (2, 10), (9, 10),
    (15, 2), (16, 2), (17, 2), (18, 2), (19, 2), (20, 2)]

theorem oneTwoTwoUpgradeLookup05At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At05 k).1))
            (oneTwoTwoUpgradeMatrix (5, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(14, 3), (13, 3), (12, 3), (11, 3), (10, 3), (9, 3), (8, 3), (1, 10), (8, 2), (9, 2),
    (10, 2), (11, 2), (12, 2), (13, 2), (14, 2)]

theorem oneTwoTwoUpgradeLookup05At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At06 k).1))
            (oneTwoTwoUpgradeMatrix (5, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 0), (1, 0), (2, 0),
    (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]

theorem oneTwoTwoUpgradeLookup05At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At07 k).1))
            (oneTwoTwoUpgradeMatrix (5, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(14, 1), (13, 1), (12, 1), (11, 1), (10, 1), (9, 1), (8, 1), (1, 8), (8, 0), (9, 0),
    (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)]

theorem oneTwoTwoUpgradeLookup05At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At08 k).1))
            (oneTwoTwoUpgradeMatrix (5, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(20, 1), (19, 1), (18, 1), (17, 1), (16, 1), (15, 1), (9, 9), (2, 8), (9, 8), (15, 0),
    (16, 0), (17, 0), (18, 0), (19, 0), (20, 0)]

theorem oneTwoTwoUpgradeLookup05At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At09 k).1))
            (oneTwoTwoUpgradeMatrix (5, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (24, 1), (23, 1), (22, 1), (21, 1), (16, 9), (10, 9), (3, 8), (10, 8),
    (16, 8), (21, 0), (22, 0), (23, 0), (24, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At10 k).1))
            (oneTwoTwoUpgradeMatrix (5, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (27, 1), (26, 1), (25, 1), (22, 9), (17, 9), (11, 9), (4, 8), (11, 8),
    (17, 8), (22, 8), (25, 0), (26, 0), (27, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At11 k).1))
            (oneTwoTwoUpgradeMatrix (5, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (28, 1), (26, 9), (23, 9), (18, 9), (12, 9), (5, 8), (12, 8), (18, 8),
    (23, 8), (26, 8), (28, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At12 k).1))
            (oneTwoTwoUpgradeMatrix (5, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (27, 9), (24, 9), (19, 9), (13, 9), (6, 8), (13, 8), (19, 8),
    (24, 8), (27, 8), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At13 k).1))
            (oneTwoTwoUpgradeMatrix (5, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 05 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup05At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 9), (14, 9), (7, 8), (14, 8), (20, 8),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup05At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (5, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup05At14 k).1))
            (oneTwoTwoUpgradeMatrix (5, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup05At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 11), (43, 11), (36, 10), (43, 10),
    (49, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At00 k).1))
            (oneTwoTwoUpgradeMatrix (6, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (56, 11), (53, 11), (48, 11), (42, 11), (35, 10), (42, 10),
    (48, 10), (53, 10), (56, 10), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At01 k).1))
            (oneTwoTwoUpgradeMatrix (6, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (57, 3), (55, 11), (52, 11), (47, 11), (41, 11), (34, 10), (41, 10),
    (47, 10), (52, 10), (55, 10), (57, 2), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At02 k).1))
            (oneTwoTwoUpgradeMatrix (6, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (56, 3), (55, 3), (54, 3), (51, 11), (46, 11), (40, 11), (33, 10), (40, 10),
    (46, 10), (51, 10), (54, 2), (55, 2), (56, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At03 k).1))
            (oneTwoTwoUpgradeMatrix (6, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (53, 3), (52, 3), (51, 3), (50, 3), (45, 11), (39, 11), (32, 10), (39, 10),
    (45, 10), (50, 2), (51, 2), (52, 2), (53, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At04 k).1))
            (oneTwoTwoUpgradeMatrix (6, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(49, 3), (48, 3), (47, 3), (46, 3), (45, 3), (44, 3), (38, 11), (31, 10), (38, 10),
    (44, 2), (45, 2), (46, 2), (47, 2), (48, 2), (49, 2)]

theorem oneTwoTwoUpgradeLookup06At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At05 k).1))
            (oneTwoTwoUpgradeMatrix (6, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(43, 3), (42, 3), (41, 3), (40, 3), (39, 3), (38, 3), (37, 3), (30, 10), (37, 2),
    (38, 2), (39, 2), (40, 2), (41, 2), (42, 2), (43, 2)]

theorem oneTwoTwoUpgradeLookup06At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At06 k).1))
            (oneTwoTwoUpgradeMatrix (6, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(36, 1), (35, 1), (34, 1), (33, 1), (32, 1), (31, 1), (30, 1), (29, 0), (30, 0),
    (31, 0), (32, 0), (33, 0), (34, 0), (35, 0), (36, 0)]

theorem oneTwoTwoUpgradeLookup06At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At07 k).1))
            (oneTwoTwoUpgradeMatrix (6, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(43, 1), (42, 1), (41, 1), (40, 1), (39, 1), (38, 1), (37, 1), (30, 8), (37, 0),
    (38, 0), (39, 0), (40, 0), (41, 0), (42, 0), (43, 0)]

theorem oneTwoTwoUpgradeLookup06At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At08 k).1))
            (oneTwoTwoUpgradeMatrix (6, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(49, 1), (48, 1), (47, 1), (46, 1), (45, 1), (44, 1), (38, 9), (31, 8), (38, 8),
    (44, 0), (45, 0), (46, 0), (47, 0), (48, 0), (49, 0)]

theorem oneTwoTwoUpgradeLookup06At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At09 k).1))
            (oneTwoTwoUpgradeMatrix (6, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (53, 1), (52, 1), (51, 1), (50, 1), (45, 9), (39, 9), (32, 8), (39, 8),
    (45, 8), (50, 0), (51, 0), (52, 0), (53, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At10 k).1))
            (oneTwoTwoUpgradeMatrix (6, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (56, 1), (55, 1), (54, 1), (51, 9), (46, 9), (40, 9), (33, 8), (40, 8),
    (46, 8), (51, 8), (54, 0), (55, 0), (56, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At11 k).1))
            (oneTwoTwoUpgradeMatrix (6, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (57, 1), (55, 9), (52, 9), (47, 9), (41, 9), (34, 8), (41, 8),
    (47, 8), (52, 8), (55, 8), (57, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At12 k).1))
            (oneTwoTwoUpgradeMatrix (6, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (56, 9), (53, 9), (48, 9), (42, 9), (35, 8), (42, 8), (48, 8),
    (53, 8), (56, 8), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At13 k).1))
            (oneTwoTwoUpgradeMatrix (6, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 06 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup06At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 9), (43, 9), (36, 8), (43, 8), (49, 8),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup06At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (6, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup06At14 k).1))
            (oneTwoTwoUpgradeMatrix (6, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup06At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At00 k).1))
            (oneTwoTwoUpgradeMatrix (7, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (79, 11), (75, 11), (70, 11), (64, 10), (70, 10),
    (75, 10), (79, 10), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At01 k).1))
            (oneTwoTwoUpgradeMatrix (7, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (81, 11), (78, 11), (74, 11), (69, 11), (63, 10), (69, 10),
    (74, 10), (78, 10), (81, 10), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At02 k).1))
            (oneTwoTwoUpgradeMatrix (7, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (81, 3), (80, 3), (77, 11), (73, 11), (68, 11), (62, 10), (68, 10),
    (73, 10), (77, 10), (80, 2), (81, 2), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At03 k).1))
            (oneTwoTwoUpgradeMatrix (7, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (79, 3), (78, 3), (77, 3), (76, 3), (72, 11), (67, 11), (61, 10), (67, 10),
    (72, 10), (76, 2), (77, 2), (78, 2), (79, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At04 k).1))
            (oneTwoTwoUpgradeMatrix (7, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (75, 3), (74, 3), (73, 3), (72, 3), (71, 3), (66, 11), (60, 10), (66, 10),
    (71, 2), (72, 2), (73, 2), (74, 2), (75, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At05 k).1))
            (oneTwoTwoUpgradeMatrix (7, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (70, 3), (69, 3), (68, 3), (67, 3), (66, 3), (65, 3), (59, 10), (65, 2),
    (66, 2), (67, 2), (68, 2), (69, 2), (70, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At06 k).1))
            (oneTwoTwoUpgradeMatrix (7, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (64, 1), (63, 1), (62, 1), (61, 1), (60, 1), (59, 1), (58, 0), (59, 0),
    (60, 0), (61, 0), (62, 0), (63, 0), (64, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At07 k).1))
            (oneTwoTwoUpgradeMatrix (7, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (70, 1), (69, 1), (68, 1), (67, 1), (66, 1), (65, 1), (59, 8), (65, 0),
    (66, 0), (67, 0), (68, 0), (69, 0), (70, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At08 k).1))
            (oneTwoTwoUpgradeMatrix (7, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (75, 1), (74, 1), (73, 1), (72, 1), (71, 1), (66, 9), (60, 8), (66, 8),
    (71, 0), (72, 0), (73, 0), (74, 0), (75, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At09 k).1))
            (oneTwoTwoUpgradeMatrix (7, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (79, 1), (78, 1), (77, 1), (76, 1), (72, 9), (67, 9), (61, 8), (67, 8),
    (72, 8), (76, 0), (77, 0), (78, 0), (79, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At10 k).1))
            (oneTwoTwoUpgradeMatrix (7, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (81, 1), (80, 1), (77, 9), (73, 9), (68, 9), (62, 8), (68, 8),
    (73, 8), (77, 8), (80, 0), (81, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At11 k).1))
            (oneTwoTwoUpgradeMatrix (7, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (81, 9), (78, 9), (74, 9), (69, 9), (63, 8), (69, 8), (74, 8),
    (78, 8), (81, 8), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At12 k).1))
            (oneTwoTwoUpgradeMatrix (7, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (79, 9), (75, 9), (70, 9), (64, 8), (70, 8), (75, 8),
    (79, 8), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At13 k).1))
            (oneTwoTwoUpgradeMatrix (7, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 07 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup07At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup07At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (7, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup07At14 k).1))
            (oneTwoTwoUpgradeMatrix (7, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup07At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At00 k).1))
            (oneTwoTwoUpgradeMatrix (8, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (94, 11), (88, 10), (94, 10), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At01 k).1))
            (oneTwoTwoUpgradeMatrix (8, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (101, 11), (98, 11), (93, 11), (87, 10), (93, 10),
    (98, 10), (101, 10), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At02 k).1))
            (oneTwoTwoUpgradeMatrix (8, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (102, 3), (100, 11), (97, 11), (92, 11), (86, 10), (92, 10),
    (97, 10), (100, 10), (102, 2), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At03 k).1))
            (oneTwoTwoUpgradeMatrix (8, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (101, 3), (100, 3), (99, 3), (96, 11), (91, 11), (85, 10), (91, 10),
    (96, 10), (99, 2), (100, 2), (101, 2), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At04 k).1))
            (oneTwoTwoUpgradeMatrix (8, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (98, 3), (97, 3), (96, 3), (95, 3), (90, 11), (84, 10), (90, 10),
    (95, 2), (96, 2), (97, 2), (98, 2), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At05 k).1))
            (oneTwoTwoUpgradeMatrix (8, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (94, 3), (93, 3), (92, 3), (91, 3), (90, 3), (89, 3), (83, 10), (89, 2),
    (90, 2), (91, 2), (92, 2), (93, 2), (94, 2), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At06 k).1))
            (oneTwoTwoUpgradeMatrix (8, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (88, 1), (87, 1), (86, 1), (85, 1), (84, 1), (83, 1), (82, 0), (83, 0),
    (84, 0), (85, 0), (86, 0), (87, 0), (88, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At07 k).1))
            (oneTwoTwoUpgradeMatrix (8, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (94, 1), (93, 1), (92, 1), (91, 1), (90, 1), (89, 1), (83, 8), (89, 0),
    (90, 0), (91, 0), (92, 0), (93, 0), (94, 0), (0, 0)]

end Freely290
