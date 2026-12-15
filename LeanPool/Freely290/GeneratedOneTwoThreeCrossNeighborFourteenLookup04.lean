/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationRepresentatives

/-! # Generated one two three cross neighbor fourteen lookup 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross neighbor fourteen upgrade lookup 04 00 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At00 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At00 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 0, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 01 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At01 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 0), (174, 0), (175, 0), (176, 0),
    (177, 0), (178, 0), (179, 0), (180, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At01 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 1, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 02 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At02 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (181, 0), (182, 0), (183, 0), (184, 0), (185, 0), (186, 0),
    (187, 0), (188, 0), (189, 0), (190, 0), (191, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At02 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 2, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 03 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At03 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (192, 0), (193, 0), (194, 0), (195, 0), (196, 0), (197, 0), (198, 0),
    (199, 0), (200, 0), (201, 0), (202, 0), (203, 0), (204, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At03 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 3, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 04 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At04 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (205, 0), (206, 0), (207, 0), (208, 0), (209, 0), (210, 0), (211, 0),
    (212, 0), (213, 0), (214, 0), (215, 0), (216, 0), (217, 0), (218, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At04 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 4, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 05 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At05 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(219, 0), (220, 0), (221, 0), (222, 0), (223, 0), (224, 0), (225, 0), (226, 0),
    (227, 0), (228, 0), (229, 0), (230, 0), (231, 0), (232, 0), (233, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At05 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 5, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 06 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At06 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(234, 0), (235, 0), (236, 0), (237, 0), (238, 0), (239, 0), (240, 0), (241, 0),
    (240, 1), (239, 1), (238, 1), (237, 1), (236, 1), (235, 1), (234, 1)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At06 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 6, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 07 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At07 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(233, 1), (232, 1), (231, 1), (230, 1), (229, 1), (228, 1), (227, 1), (226, 1),
    (225, 1), (224, 1), (223, 1), (222, 1), (221, 1), (220, 1), (219, 1)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At07 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 7, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 08 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At08 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(218, 1), (217, 1), (216, 1), (215, 1), (214, 1), (213, 1), (212, 1), (211, 1),
    (210, 1), (209, 1), (208, 1), (207, 1), (206, 1), (205, 1), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At08 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 8, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 09 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At09 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(204, 1), (203, 1), (202, 1), (201, 1), (200, 1), (199, 1), (198, 1), (197, 1),
    (196, 1), (195, 1), (194, 1), (193, 1), (192, 1), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At09 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 9, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 10 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At10 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (191, 1), (190, 1), (189, 1), (188, 1), (187, 1), (186, 1), (185, 1),
    (184, 1), (183, 1), (182, 1), (181, 1), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At10 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 10, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 11 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At11 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (180, 1), (179, 1), (178, 1), (177, 1), (176, 1), (175, 1), (174, 1),
    (173, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At11 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 11, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 04 12 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup04At12 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup04At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (4, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At12 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (4, 12, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup block 04 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock04 :
    Fin 13 → (Fin 15 → (Fin 242 × Fin 4)) :=
  ![oneTwoThreeCrossNeighborFourteenUpgradeLookup04At00,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At01,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At02,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At03,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At04,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At05,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At06,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At07,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At08,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At09,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At10,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At11,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup04At12]

end Freely290
