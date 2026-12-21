/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFourEscalationRepresentatives
import LeanPool.Freely290.OneTwoFourBasisReplay

/-! # Checked signed 124 substitutions for first coordinate index 13
-/


@[expose] public section

namespace Freely290

open scoped OneTwoFourBasisReplay

/-- The one two four upgrade lookup 13 00 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At00 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At00_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At00 k).1))
            (oneTwoFourUpgradeMatrix (13, 0, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At00 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 01 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At01 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At01_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At01 k).1))
            (oneTwoFourUpgradeMatrix (13, 1, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At01 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 02 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At02 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At02_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At02 k).1))
            (oneTwoFourUpgradeMatrix (13, 2, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At02 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 03 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At03 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At03_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At03 k).1))
            (oneTwoFourUpgradeMatrix (13, 3, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At03 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 04 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At04 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (743, 3), (742, 3), (741, 2), (742, 2), (743, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At04_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At04 k).1))
            (oneTwoFourUpgradeMatrix (13, 4, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At04 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 05 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At05 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (740, 3),
    (739, 3), (738, 3), (737, 3), (736, 3), (735, 2), (736, 2), (737, 2), (738, 2),
    (739, 2), (740, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup13At05_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At05 k).1))
            (oneTwoFourUpgradeMatrix (13, 5, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At05 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 06 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At06 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (734, 3), (733, 3),
    (732, 3), (731, 3), (730, 3), (729, 3), (728, 2), (729, 2), (730, 2), (731, 2),
    (732, 2), (733, 2), (734, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup13At06_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At06 k).1))
            (oneTwoFourUpgradeMatrix (13, 6, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At06 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 07 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At07 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (727, 3), (726, 3), (725, 3),
    (724, 3), (723, 3), (722, 3), (721, 3), (720, 2), (721, 2), (722, 2), (723, 2),
    (724, 2), (725, 2), (726, 2), (727, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At07_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At07 k).1))
            (oneTwoFourUpgradeMatrix (13, 7, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At07 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 08 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At08 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (719, 3), (718, 3), (717, 3),
    (716, 3), (715, 3), (714, 3), (713, 3), (712, 3), (711, 2), (712, 2), (713, 2),
    (714, 2), (715, 2), (716, 2), (717, 2), (718, 2), (719, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At08_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At08 k).1))
            (oneTwoFourUpgradeMatrix (13, 8, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At08 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 09 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At09 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (710, 3), (709, 3), (708, 3),
    (707, 3), (706, 3), (705, 3), (704, 3), (703, 3), (702, 2), (703, 2), (704, 2),
    (705, 2), (706, 2), (707, 2), (708, 2), (709, 2), (710, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At09_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At09 k).1))
            (oneTwoFourUpgradeMatrix (13, 9, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At09 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 10 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At10 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (701, 1), (700, 1), (699, 1),
    (698, 1), (697, 1), (696, 1), (695, 1), (694, 1), (693, 0), (694, 0), (695, 0),
    (696, 0), (697, 0), (698, 0), (699, 0), (700, 0), (701, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At10_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At10 k).1))
            (oneTwoFourUpgradeMatrix (13, 10, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At10 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 11 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At11 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (710, 1), (709, 1), (708, 1),
    (707, 1), (706, 1), (705, 1), (704, 1), (703, 1), (702, 0), (703, 0), (704, 0),
    (705, 0), (706, 0), (707, 0), (708, 0), (709, 0), (710, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At11_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At11 k).1))
            (oneTwoFourUpgradeMatrix (13, 11, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At11 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 12 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At12 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (719, 1), (718, 1), (717, 1),
    (716, 1), (715, 1), (714, 1), (713, 1), (712, 1), (711, 0), (712, 0), (713, 0),
    (714, 0), (715, 0), (716, 0), (717, 0), (718, 0), (719, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At12_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At12 k).1))
            (oneTwoFourUpgradeMatrix (13, 12, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At12 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 13 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At13 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (727, 1), (726, 1), (725, 1),
    (724, 1), (723, 1), (722, 1), (721, 1), (720, 0), (721, 0), (722, 0), (723, 0),
    (724, 0), (725, 0), (726, 0), (727, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At13_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At13 k).1))
            (oneTwoFourUpgradeMatrix (13, 13, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At13 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 14 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At14 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (734, 1), (733, 1),
    (732, 1), (731, 1), (730, 1), (729, 1), (728, 0), (729, 0), (730, 0), (731, 0),
    (732, 0), (733, 0), (734, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup13At14_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At14 k).1))
            (oneTwoFourUpgradeMatrix (13, 14, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At14 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 15 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At15 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (740, 1),
    (739, 1), (738, 1), (737, 1), (736, 1), (735, 0), (736, 0), (737, 0), (738, 0),
    (739, 0), (740, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup13At15_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At15 k).1))
            (oneTwoFourUpgradeMatrix (13, 15, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At15 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 16 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At16 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (743, 1), (742, 1), (741, 0), (742, 0), (743, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At16_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At16 k).1))
            (oneTwoFourUpgradeMatrix (13, 16, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At16 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 17 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At17 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At17_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 17, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At17 k).1))
            (oneTwoFourUpgradeMatrix (13, 17, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At17 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 18 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At18 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At18_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 18, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At18 k).1))
            (oneTwoFourUpgradeMatrix (13, 18, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At18 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 19 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At19 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At19_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 19, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At19 k).1))
            (oneTwoFourUpgradeMatrix (13, 19, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At19 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 13 20 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup13At20 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup13At20_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (13, 20, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup13At20 k).1))
            (oneTwoFourUpgradeMatrix (13, 20, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup13At20 k).2) =
          true :=
  by decide +kernel

end Freely290
