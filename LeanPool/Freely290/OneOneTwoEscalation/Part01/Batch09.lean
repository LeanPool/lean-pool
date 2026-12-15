/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch06
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch08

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

theorem oneOneTwoUpgradeLookup11At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At03 k).1))
            (oneOneTwoUpgradeMatrix (11, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 11), (192, 11), (191, 11), (190, 11), (189, 11),
    (188, 11), (187, 11), (186, 10), (187, 10), (188, 10), (189, 10), (190, 10),
    (191, 10), (192, 10), (193, 10), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At04 k).1))
            (oneOneTwoUpgradeMatrix (11, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 11), (158, 11), (157, 11), (156, 11), (155, 11), (154, 11),
    (153, 11), (152, 11), (151, 10), (152, 10), (153, 10), (154, 10), (155, 10),
    (156, 10), (157, 10), (158, 10), (159, 10), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At05 k).1))
            (oneOneTwoUpgradeMatrix (11, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 11), (110, 11), (109, 11), (108, 11), (107, 11), (106, 11),
    (105, 11), (104, 11), (103, 10), (104, 10), (105, 10), (106, 10), (107, 10),
    (108, 10), (109, 10), (110, 10), (111, 10), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At06 k).1))
            (oneOneTwoUpgradeMatrix (11, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (51, 9), (50, 9), (49, 9), (48, 9), (47, 9), (46, 9), (45, 9),
    (44, 9), (43, 8), (44, 8), (45, 8), (46, 8), (47, 8), (48, 8), (49, 8), (50, 8),
    (51, 8), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At07 k).1))
            (oneOneTwoUpgradeMatrix (11, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 9), (110, 9), (109, 9), (108, 9), (107, 9), (106, 9), (105, 9),
    (104, 9), (103, 8), (104, 8), (105, 8), (106, 8), (107, 8), (108, 8), (109, 8),
    (110, 8), (111, 8), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At08 k).1))
            (oneOneTwoUpgradeMatrix (11, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 9), (158, 9), (157, 9), (156, 9), (155, 9), (154, 9), (153, 9),
    (152, 9), (151, 8), (152, 8), (153, 8), (154, 8), (155, 8), (156, 8), (157, 8),
    (158, 8), (159, 8), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At09 k).1))
            (oneOneTwoUpgradeMatrix (11, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 9), (192, 9), (191, 9), (190, 9), (189, 9), (188, 9),
    (187, 9), (186, 8), (187, 8), (188, 8), (189, 8), (190, 8), (191, 8), (192, 8),
    (193, 8), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At10 k).1))
            (oneOneTwoUpgradeMatrix (11, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (212, 1), (211, 1), (210, 1), (209, 1), (208, 1),
    (207, 1), (206, 0), (207, 0), (208, 0), (209, 0), (210, 0), (211, 0), (212, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At11 k).1))
            (oneOneTwoUpgradeMatrix (11, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 1), (217, 1), (216, 1), (215, 1),
    (214, 1), (213, 0), (214, 0), (215, 0), (216, 0), (217, 0), (218, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup11At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At12 k).1))
            (oneOneTwoUpgradeMatrix (11, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 1), (220, 1),
    (219, 0), (220, 0), (221, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup11At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At13 k).1))
            (oneOneTwoUpgradeMatrix (11, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 11 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup11At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup11At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup11At14 k).1))
            (oneOneTwoUpgradeMatrix (11, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup11At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup12At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At00 k).1))
            (oneOneTwoUpgradeMatrix (12, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup12At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At01 k).1))
            (oneOneTwoUpgradeMatrix (12, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (225, 3), (224, 3), (223, 3),
    (222, 2), (223, 2), (224, 2), (225, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At02 k).1))
            (oneOneTwoUpgradeMatrix (12, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 11), (217, 11), (216, 11), (215, 11),
    (214, 11), (213, 10), (214, 10), (215, 10), (216, 10), (217, 10), (218, 10), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At03 k).1))
            (oneOneTwoUpgradeMatrix (12, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 11), (199, 11), (198, 11), (197, 11), (196, 11),
    (195, 11), (194, 10), (195, 10), (196, 10), (197, 10), (198, 10), (199, 10),
    (200, 10), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At04 k).1))
            (oneOneTwoUpgradeMatrix (12, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 11), (166, 11), (165, 11), (164, 11), (163, 11),
    (162, 11), (161, 11), (160, 10), (161, 10), (162, 10), (163, 10), (164, 10),
    (165, 10), (166, 10), (167, 10), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At05 k).1))
            (oneOneTwoUpgradeMatrix (12, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 11), (118, 11), (117, 11), (116, 11), (115, 11),
    (114, 11), (113, 11), (112, 10), (113, 10), (114, 10), (115, 10), (116, 10),
    (117, 10), (118, 10), (119, 10), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At06 k).1))
            (oneOneTwoUpgradeMatrix (12, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (59, 9), (58, 9), (57, 9), (56, 9), (55, 9), (54, 9), (53, 9),
    (52, 8), (53, 8), (54, 8), (55, 8), (56, 8), (57, 8), (58, 8), (59, 8), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At07 k).1))
            (oneOneTwoUpgradeMatrix (12, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 9), (118, 9), (117, 9), (116, 9), (115, 9), (114, 9),
    (113, 9), (112, 8), (113, 8), (114, 8), (115, 8), (116, 8), (117, 8), (118, 8),
    (119, 8), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At08 k).1))
            (oneOneTwoUpgradeMatrix (12, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 9), (166, 9), (165, 9), (164, 9), (163, 9), (162, 9),
    (161, 9), (160, 8), (161, 8), (162, 8), (163, 8), (164, 8), (165, 8), (166, 8),
    (167, 8), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At09 k).1))
            (oneOneTwoUpgradeMatrix (12, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 9), (199, 9), (198, 9), (197, 9), (196, 9),
    (195, 9), (194, 8), (195, 8), (196, 8), (197, 8), (198, 8), (199, 8), (200, 8),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At10 k).1))
            (oneOneTwoUpgradeMatrix (12, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 9), (217, 9), (216, 9), (215, 9),
    (214, 9), (213, 8), (214, 8), (215, 8), (216, 8), (217, 8), (218, 8), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At11 k).1))
            (oneOneTwoUpgradeMatrix (12, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (225, 1), (224, 1), (223, 1),
    (222, 0), (223, 0), (224, 0), (225, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup12At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At12 k).1))
            (oneOneTwoUpgradeMatrix (12, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup12At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At13 k).1))
            (oneOneTwoUpgradeMatrix (12, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 12 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup12At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup12At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup12At14 k).1))
            (oneOneTwoUpgradeMatrix (12, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup12At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At00 k).1))
            (oneOneTwoUpgradeMatrix (13, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At01 k).1))
            (oneOneTwoUpgradeMatrix (13, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At02 k).1))
            (oneOneTwoUpgradeMatrix (13, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 11), (220, 11),
    (219, 10), (220, 10), (221, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

end Freely290
