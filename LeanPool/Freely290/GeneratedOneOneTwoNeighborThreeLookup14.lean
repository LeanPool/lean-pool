/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoNeighborThreeEscalationRepresentatives

/-! # Generated one one two neighbor three lookup 14

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup 14 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At00 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At00_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At00 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 0, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At01 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At01_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At01 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 1, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At02 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At02_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At02 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 2, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 03 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At03 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At03_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At03 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 3, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 04 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At04 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At04_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At04 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 4, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 05 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At05 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At05_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At05 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 5, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 06 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At06 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At06_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At06 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 6, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 07 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At07 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (551, 7), (552, 7), (553, 5), (552, 5),
    (551, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At07_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At07 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 7, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 08 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At08 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (554, 7), (555, 7), (556, 7), (556, 5), (555, 5),
    (554, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At08_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At08 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 8, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 09 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At09 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (557, 7), (558, 7), (559, 7), (560, 5), (559, 5), (558, 5),
    (557, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At09_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At09 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 9, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 10 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At10 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (561, 6), (562, 6), (563, 6), (564, 6), (564, 4), (563, 4), (562, 4),
    (561, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At10_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At10 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 10, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 11 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At11 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (557, 6), (558, 6), (559, 6), (560, 4), (559, 4), (558, 4), (557, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At11_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At11 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 11, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At12 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (554, 6), (555, 6), (556, 6), (556, 4), (555, 4), (554, 4), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At12_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At12 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 12, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At13 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (551, 6), (552, 6), (553, 4), (552, 4), (551, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At13_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At13 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 13, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At14 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At14_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At14 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 14, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 15 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At15 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At15_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 15, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At15 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 15, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At15 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 16 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At16 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At16_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 16, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At16 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 16, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At16 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 17 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At17 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At17_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 17, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At17 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 17, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At17 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 18 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At18 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At18_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 18, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At18 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 18, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At18 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 19 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At19 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At19_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 19, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At19 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 19, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At19 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 14 20 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup14At20 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup14At20_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, 20, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup14At20 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, 20, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup14At20 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup block 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookupBlock14 : Fin 21 → (Fin 33 → (Fin 565 × Fin 8)) :=
  ![oneOneTwoNeighborThreeUpgradeLookup14At00, oneOneTwoNeighborThreeUpgradeLookup14At01,
    oneOneTwoNeighborThreeUpgradeLookup14At02, oneOneTwoNeighborThreeUpgradeLookup14At03,
    oneOneTwoNeighborThreeUpgradeLookup14At04, oneOneTwoNeighborThreeUpgradeLookup14At05,
    oneOneTwoNeighborThreeUpgradeLookup14At06, oneOneTwoNeighborThreeUpgradeLookup14At07,
    oneOneTwoNeighborThreeUpgradeLookup14At08, oneOneTwoNeighborThreeUpgradeLookup14At09,
    oneOneTwoNeighborThreeUpgradeLookup14At10, oneOneTwoNeighborThreeUpgradeLookup14At11,
    oneOneTwoNeighborThreeUpgradeLookup14At12, oneOneTwoNeighborThreeUpgradeLookup14At13,
    oneOneTwoNeighborThreeUpgradeLookup14At14, oneOneTwoNeighborThreeUpgradeLookup14At15,
    oneOneTwoNeighborThreeUpgradeLookup14At16, oneOneTwoNeighborThreeUpgradeLookup14At17,
    oneOneTwoNeighborThreeUpgradeLookup14At18, oneOneTwoNeighborThreeUpgradeLookup14At19,
    oneOneTwoNeighborThreeUpgradeLookup14At20]

end Freely290
