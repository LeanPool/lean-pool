/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoNeighborThreeEscalationRepresentatives

/-! # Generated one one two neighbor three lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup 01 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At00 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At00_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At00 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 0, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At01 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At01_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At01 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 1, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At02 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At02_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At02 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 2, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 03 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At03 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At03_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At03 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 3, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 04 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At04 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (511, 3), (512, 3), (513, 1),
    (512, 1), (511, 1), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At04_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At04 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 4, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 05 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At05 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (514, 3), (515, 3), (516, 3), (517, 3), (517, 1),
    (516, 1), (515, 1), (514, 1), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At05_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At05 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 5, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 06 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At06 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (518, 3), (519, 3), (520, 3), (521, 3), (522, 3), (523, 1), (522, 1),
    (521, 1), (520, 1), (519, 1), (518, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At06_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At06 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 6, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 07 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At07 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (524, 3), (525, 3), (526, 3), (527, 3), (528, 3), (529, 3), (529, 1),
    (528, 1), (527, 1), (526, 1), (525, 1), (524, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At07_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At07 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 7, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 08 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At08 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (530, 3), (531, 3), (532, 3), (533, 3), (534, 3), (535, 3), (536, 1), (535, 1),
    (534, 1), (533, 1), (532, 1), (531, 1), (530, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At08_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At08 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 8, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 09 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At09 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (537, 3),
    (538, 3), (539, 3), (540, 3), (541, 3), (542, 3), (543, 3), (543, 1), (542, 1),
    (541, 1), (540, 1), (539, 1), (538, 1), (537, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At09_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At09 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 9, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 10 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At10 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (544, 2),
    (545, 2), (546, 2), (547, 2), (548, 2), (549, 2), (550, 0), (549, 0), (548, 0),
    (547, 0), (546, 0), (545, 0), (544, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At10_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At10 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 10, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 11 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At11 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (537, 2), (538, 2),
    (539, 2), (540, 2), (541, 2), (542, 2), (543, 2), (543, 0), (542, 0), (541, 0),
    (540, 0), (539, 0), (538, 0), (537, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At11_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At11 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 11, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At12 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (530, 2), (531, 2),
    (532, 2), (533, 2), (534, 2), (535, 2), (536, 0), (535, 0), (534, 0), (533, 0),
    (532, 0), (531, 0), (530, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At12_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At12 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 12, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At13 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524, 2), (525, 2),
    (526, 2), (527, 2), (528, 2), (529, 2), (529, 0), (528, 0), (527, 0), (526, 0),
    (525, 0), (524, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At13_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At13 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 13, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At14 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 2), (519, 2),
    (520, 2), (521, 2), (522, 2), (523, 0), (522, 0), (521, 0), (520, 0), (519, 0),
    (518, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At14_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At14 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 14, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 15 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At15 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (514, 2),
    (515, 2), (516, 2), (517, 2), (517, 0), (516, 0), (515, 0), (514, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At15_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 15, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At15 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 15, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At15 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 16 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At16 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (511, 2), (512, 2), (513, 0), (512, 0), (511, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At16_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 16, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At16 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 16, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At16 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 17 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At17 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At17_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 17, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At17 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 17, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At17 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 18 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At18 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At18_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 18, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At18 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 18, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At18 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 19 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At19 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At19_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 19, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At19 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 19, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At19 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 01 20 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup01At20 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup01At20_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, 20, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup01At20 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, 20, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup01At20 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup block 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookupBlock01 : Fin 21 → (Fin 33 → (Fin 565 × Fin 8)) :=
  ![oneOneTwoNeighborThreeUpgradeLookup01At00, oneOneTwoNeighborThreeUpgradeLookup01At01,
    oneOneTwoNeighborThreeUpgradeLookup01At02, oneOneTwoNeighborThreeUpgradeLookup01At03,
    oneOneTwoNeighborThreeUpgradeLookup01At04, oneOneTwoNeighborThreeUpgradeLookup01At05,
    oneOneTwoNeighborThreeUpgradeLookup01At06, oneOneTwoNeighborThreeUpgradeLookup01At07,
    oneOneTwoNeighborThreeUpgradeLookup01At08, oneOneTwoNeighborThreeUpgradeLookup01At09,
    oneOneTwoNeighborThreeUpgradeLookup01At10, oneOneTwoNeighborThreeUpgradeLookup01At11,
    oneOneTwoNeighborThreeUpgradeLookup01At12, oneOneTwoNeighborThreeUpgradeLookup01At13,
    oneOneTwoNeighborThreeUpgradeLookup01At14, oneOneTwoNeighborThreeUpgradeLookup01At15,
    oneOneTwoNeighborThreeUpgradeLookup01At16, oneOneTwoNeighborThreeUpgradeLookup01At17,
    oneOneTwoNeighborThreeUpgradeLookup01At18, oneOneTwoNeighborThreeUpgradeLookup01At19,
    oneOneTwoNeighborThreeUpgradeLookup01At20]

end Freely290
