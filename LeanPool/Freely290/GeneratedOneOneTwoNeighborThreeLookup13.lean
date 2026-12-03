/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoNeighborThreeEscalationRepresentatives

/-! # Generated one one two neighbor three lookup 13

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup 13 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At00 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At00_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At00 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 0, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At01 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At01_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At01 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 1, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At02 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At02_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At02 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 2, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 03 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At03 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At03_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At03 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 3, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 04 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At04 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (511, 7), (512, 7),
    (513, 5), (512, 5), (511, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At04_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At04 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 4, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 05 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At05 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (514, 7), (515, 7), (516, 7),
    (517, 7), (517, 5), (516, 5), (515, 5), (514, 5), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At05_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At05 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 5, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 06 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At06 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (518, 7), (519, 7), (520, 7), (521, 7), (522, 7),
    (523, 5), (522, 5), (521, 5), (520, 5), (519, 5), (518, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At06_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At06 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 6, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 07 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At07 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (524, 7), (525, 7), (526, 7), (527, 7), (528, 7), (529, 7),
    (529, 5), (528, 5), (527, 5), (526, 5), (525, 5), (524, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At07_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At07 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 7, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 08 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At08 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (530, 7), (531, 7), (532, 7), (533, 7), (534, 7), (535, 7), (536, 5),
    (535, 5), (534, 5), (533, 5), (532, 5), (531, 5), (530, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At08_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At08 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 8, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 09 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At09 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (537, 7), (538, 7), (539, 7), (540, 7), (541, 7), (542, 7), (543, 7),
    (543, 5), (542, 5), (541, 5), (540, 5), (539, 5), (538, 5), (537, 5), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At09_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At09 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 9, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 10 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At10 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (544, 6), (545, 6), (546, 6), (547, 6), (548, 6), (549, 6), (550, 4),
    (549, 4), (548, 4), (547, 4), (546, 4), (545, 4), (544, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At10_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At10 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 10, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 11 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At11 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(537, 6), (538, 6), (539, 6), (540, 6), (541, 6), (542, 6), (543, 6), (543, 4),
    (542, 4), (541, 4), (540, 4), (539, 4), (538, 4), (537, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At11_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At11 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 11, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At12 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(530, 6), (531, 6), (532, 6), (533, 6), (534, 6), (535, 6), (536, 4), (535, 4),
    (534, 4), (533, 4), (532, 4), (531, 4), (530, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At12_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At12 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 12, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At13 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(524, 6), (525, 6), (526, 6), (527, 6), (528, 6), (529, 6), (529, 4), (528, 4),
    (527, 4), (526, 4), (525, 4), (524, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At13_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At13 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 13, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At14 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(518, 6), (519, 6), (520, 6), (521, 6), (522, 6), (523, 4), (522, 4), (521, 4),
    (520, 4), (519, 4), (518, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At14_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At14 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 14, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 15 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At15 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (514, 6), (515, 6), (516, 6), (517, 6), (517, 4), (516, 4), (515, 4),
    (514, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At15_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 15, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At15 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 15, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At15 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 16 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At16 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (511, 6), (512, 6), (513, 4), (512, 4), (511, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At16_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 16, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At16 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 16, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At16 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 17 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At17 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At17_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 17, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At17 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 17, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At17 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 18 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At18 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At18_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 18, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At18 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 18, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At18 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 19 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At19 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At19_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 19, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At19 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 19, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At19 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 13 20 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup13At20 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup13At20_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, 20, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup13At20 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, 20, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup13At20 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup block 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookupBlock13 : Fin 21 → (Fin 33 → (Fin 565 × Fin 8)) :=
  ![oneOneTwoNeighborThreeUpgradeLookup13At00, oneOneTwoNeighborThreeUpgradeLookup13At01,
    oneOneTwoNeighborThreeUpgradeLookup13At02, oneOneTwoNeighborThreeUpgradeLookup13At03,
    oneOneTwoNeighborThreeUpgradeLookup13At04, oneOneTwoNeighborThreeUpgradeLookup13At05,
    oneOneTwoNeighborThreeUpgradeLookup13At06, oneOneTwoNeighborThreeUpgradeLookup13At07,
    oneOneTwoNeighborThreeUpgradeLookup13At08, oneOneTwoNeighborThreeUpgradeLookup13At09,
    oneOneTwoNeighborThreeUpgradeLookup13At10, oneOneTwoNeighborThreeUpgradeLookup13At11,
    oneOneTwoNeighborThreeUpgradeLookup13At12, oneOneTwoNeighborThreeUpgradeLookup13At13,
    oneOneTwoNeighborThreeUpgradeLookup13At14, oneOneTwoNeighborThreeUpgradeLookup13At15,
    oneOneTwoNeighborThreeUpgradeLookup13At16, oneOneTwoNeighborThreeUpgradeLookup13At17,
    oneOneTwoNeighborThreeUpgradeLookup13At18, oneOneTwoNeighborThreeUpgradeLookup13At19,
    oneOneTwoNeighborThreeUpgradeLookup13At20]

end Freely290
