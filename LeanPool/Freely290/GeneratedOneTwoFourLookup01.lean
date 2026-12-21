/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFourEscalationRepresentatives
import LeanPool.Freely290.OneTwoFourBasisReplay

/-! # Checked signed 124 substitutions for first coordinate index 1
-/


@[expose] public section

namespace Freely290

open scoped OneTwoFourBasisReplay

/-- The one two four upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At00 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At00_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At00 k).1))
            (oneTwoFourUpgradeMatrix (1, 0, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At01 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At01_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At01 k).1))
            (oneTwoFourUpgradeMatrix (1, 1, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At02 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At02_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At02 k).1))
            (oneTwoFourUpgradeMatrix (1, 2, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At03 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At03_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At03 k).1))
            (oneTwoFourUpgradeMatrix (1, 3, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At04 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (743, 7), (742, 7), (741, 6), (742, 6), (743, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At04_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At04 k).1))
            (oneTwoFourUpgradeMatrix (1, 4, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At05 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (740, 7),
    (739, 7), (738, 7), (737, 7), (736, 7), (735, 6), (736, 6), (737, 6), (738, 6),
    (739, 6), (740, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup01At05_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At05 k).1))
            (oneTwoFourUpgradeMatrix (1, 5, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At06 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (734, 7), (733, 7),
    (732, 7), (731, 7), (730, 7), (729, 7), (728, 6), (729, 6), (730, 6), (731, 6),
    (732, 6), (733, 6), (734, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup01At06_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At06 k).1))
            (oneTwoFourUpgradeMatrix (1, 6, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At07 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (727, 7), (726, 7), (725, 7),
    (724, 7), (723, 7), (722, 7), (721, 7), (720, 6), (721, 6), (722, 6), (723, 6),
    (724, 6), (725, 6), (726, 6), (727, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At07_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At07 k).1))
            (oneTwoFourUpgradeMatrix (1, 7, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At08 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (719, 7), (718, 7), (717, 7),
    (716, 7), (715, 7), (714, 7), (713, 7), (712, 7), (711, 6), (712, 6), (713, 6),
    (714, 6), (715, 6), (716, 6), (717, 6), (718, 6), (719, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At08_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At08 k).1))
            (oneTwoFourUpgradeMatrix (1, 8, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At09 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (710, 7), (709, 7), (708, 7),
    (707, 7), (706, 7), (705, 7), (704, 7), (703, 7), (702, 6), (703, 6), (704, 6),
    (705, 6), (706, 6), (707, 6), (708, 6), (709, 6), (710, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At09_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At09 k).1))
            (oneTwoFourUpgradeMatrix (1, 9, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At10 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (701, 5), (700, 5), (699, 5),
    (698, 5), (697, 5), (696, 5), (695, 5), (694, 5), (693, 4), (694, 4), (695, 4),
    (696, 4), (697, 4), (698, 4), (699, 4), (700, 4), (701, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At10_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At10 k).1))
            (oneTwoFourUpgradeMatrix (1, 10, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At11 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (710, 5), (709, 5), (708, 5),
    (707, 5), (706, 5), (705, 5), (704, 5), (703, 5), (702, 4), (703, 4), (704, 4),
    (705, 4), (706, 4), (707, 4), (708, 4), (709, 4), (710, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At11_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At11 k).1))
            (oneTwoFourUpgradeMatrix (1, 11, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At12 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (719, 5), (718, 5), (717, 5),
    (716, 5), (715, 5), (714, 5), (713, 5), (712, 5), (711, 4), (712, 4), (713, 4),
    (714, 4), (715, 4), (716, 4), (717, 4), (718, 4), (719, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At12_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At12 k).1))
            (oneTwoFourUpgradeMatrix (1, 12, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 13 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At13 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (727, 5), (726, 5), (725, 5),
    (724, 5), (723, 5), (722, 5), (721, 5), (720, 4), (721, 4), (722, 4), (723, 4),
    (724, 4), (725, 4), (726, 4), (727, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At13_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At13 k).1))
            (oneTwoFourUpgradeMatrix (1, 13, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 14 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At14 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (734, 5), (733, 5),
    (732, 5), (731, 5), (730, 5), (729, 5), (728, 4), (729, 4), (730, 4), (731, 4),
    (732, 4), (733, 4), (734, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup01At14_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At14 k).1))
            (oneTwoFourUpgradeMatrix (1, 14, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 15 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At15 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (740, 5),
    (739, 5), (738, 5), (737, 5), (736, 5), (735, 4), (736, 4), (737, 4), (738, 4),
    (739, 4), (740, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup01At15_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At15 k).1))
            (oneTwoFourUpgradeMatrix (1, 15, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At15 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 16 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At16 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (743, 5), (742, 5), (741, 4), (742, 4), (743, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At16_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At16 k).1))
            (oneTwoFourUpgradeMatrix (1, 16, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At16 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 17 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At17 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At17_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 17, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At17 k).1))
            (oneTwoFourUpgradeMatrix (1, 17, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At17 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 18 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At18 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At18_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 18, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At18 k).1))
            (oneTwoFourUpgradeMatrix (1, 18, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At18 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 19 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At19 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At19_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 19, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At19 k).1))
            (oneTwoFourUpgradeMatrix (1, 19, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At19 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 01 20 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup01At20 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup01At20_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (1, 20, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup01At20 k).1))
            (oneTwoFourUpgradeMatrix (1, 20, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup01At20 k).2) =
          true :=
  by decide +kernel

end Freely290
