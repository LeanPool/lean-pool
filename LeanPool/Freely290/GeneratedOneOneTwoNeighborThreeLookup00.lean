/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoNeighborThreeEscalationRepresentatives

/-! # Generated one one two neighbor three lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup 00 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At00 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At00_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At00 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 0, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At01 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At01_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At01 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 1, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At02 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At02_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At02 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 2, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 03 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At03 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At03_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At03 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 3, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 04 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At04 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At04_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At04 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 4, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 05 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At05 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At05_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At05 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 5, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 06 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At06 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At06_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At06 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 6, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 07 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At07 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (551, 3), (552, 3), (553, 1),
    (552, 1), (551, 1), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At07_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At07 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 7, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 08 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At08 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (554, 3), (555, 3), (556, 3), (556, 1),
    (555, 1), (554, 1), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At08_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At08 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 8, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 09 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At09 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (557, 3), (558, 3), (559, 3), (560, 1), (559, 1),
    (558, 1), (557, 1), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At09_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At09 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 9, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 10 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At10 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (561, 2), (562, 2), (563, 2), (564, 2), (564, 0), (563, 0),
    (562, 0), (561, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At10_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At10 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 10, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 11 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At11 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (557, 2), (558, 2), (559, 2), (560, 0), (559, 0), (558, 0),
    (557, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At11_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At11 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 11, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At12 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (554, 2), (555, 2), (556, 2), (556, 0), (555, 0), (554, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At12_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At12 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 12, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At13 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (551, 2), (552, 2), (553, 0), (552, 0), (551, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At13_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At13 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 13, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At14 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At14_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At14 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 14, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 15 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At15 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At15_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 15, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At15 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 15, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At15 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 16 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At16 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At16_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 16, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At16 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 16, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At16 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 17 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At17 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At17_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 17, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At17 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 17, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At17 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 18 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At18 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At18_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 18, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At18 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 18, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At18 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 19 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At19 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At19_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 19, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At19 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 19, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At19 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 00 20 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup00At20 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup00At20_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, 20, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup00At20 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, 20, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup00At20 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup block 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookupBlock00 : Fin 21 → (Fin 33 → (Fin 565 × Fin 8)) :=
  ![oneOneTwoNeighborThreeUpgradeLookup00At00, oneOneTwoNeighborThreeUpgradeLookup00At01,
    oneOneTwoNeighborThreeUpgradeLookup00At02, oneOneTwoNeighborThreeUpgradeLookup00At03,
    oneOneTwoNeighborThreeUpgradeLookup00At04, oneOneTwoNeighborThreeUpgradeLookup00At05,
    oneOneTwoNeighborThreeUpgradeLookup00At06, oneOneTwoNeighborThreeUpgradeLookup00At07,
    oneOneTwoNeighborThreeUpgradeLookup00At08, oneOneTwoNeighborThreeUpgradeLookup00At09,
    oneOneTwoNeighborThreeUpgradeLookup00At10, oneOneTwoNeighborThreeUpgradeLookup00At11,
    oneOneTwoNeighborThreeUpgradeLookup00At12, oneOneTwoNeighborThreeUpgradeLookup00At13,
    oneOneTwoNeighborThreeUpgradeLookup00At14, oneOneTwoNeighborThreeUpgradeLookup00At15,
    oneOneTwoNeighborThreeUpgradeLookup00At16, oneOneTwoNeighborThreeUpgradeLookup00At17,
    oneOneTwoNeighborThreeUpgradeLookup00At18, oneOneTwoNeighborThreeUpgradeLookup00At19,
    oneOneTwoNeighborThreeUpgradeLookup00At20]

end Freely290
