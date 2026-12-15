/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoNeighborThreeEscalationRepresentatives

/-! # Generated one one two neighbor three lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup 02 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At00 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At00_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At00 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 0, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At01 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At01_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At01 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 1, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At02 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At02_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At02 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 2, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 03 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At03 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (455, 3), (456, 3), (457, 3), (458, 1), (457, 1),
    (456, 1), (455, 1), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At03_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At03 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 3, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 04 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At04 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (459, 3), (460, 3), (461, 3), (462, 3), (463, 3), (463, 1), (462, 1),
    (461, 1), (460, 1), (459, 1), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At04_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At04 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 4, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 05 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At05 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (464, 3), (465, 3), (466, 3), (467, 3), (468, 3), (469, 3), (470, 1), (469, 1),
    (468, 1), (467, 1), (466, 1), (465, 1), (464, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At05_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At05 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 5, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 06 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At06 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (471, 3),
    (472, 3), (473, 3), (474, 3), (475, 3), (476, 3), (477, 3), (477, 1), (476, 1),
    (475, 1), (474, 1), (473, 1), (472, 1), (471, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At06_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At06 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 6, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 07 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At07 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (478, 3), (479, 3),
    (480, 3), (481, 3), (482, 3), (483, 3), (484, 3), (485, 1), (484, 1), (483, 1),
    (482, 1), (481, 1), (480, 1), (479, 1), (478, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At07_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At07 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 7, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 08 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At08 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (486, 3), (487, 3), (488, 3),
    (489, 3), (490, 3), (491, 3), (492, 3), (493, 3), (493, 1), (492, 1), (491, 1),
    (490, 1), (489, 1), (488, 1), (487, 1), (486, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At08_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At08 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 8, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 09 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At09 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (494, 3), (495, 3), (496, 3),
    (497, 3), (498, 3), (499, 3), (500, 3), (501, 3), (502, 1), (501, 1), (500, 1),
    (499, 1), (498, 1), (497, 1), (496, 1), (495, 1), (494, 1)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At09_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At09 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 9, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 10 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At10 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (503, 2), (504, 2), (505, 2),
    (506, 2), (507, 2), (508, 2), (509, 2), (510, 2), (510, 0), (509, 0), (508, 0),
    (507, 0), (506, 0), (505, 0), (504, 0), (503, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At10_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At10 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 10, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 11 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At11 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (494, 2), (495, 2), (496, 2), (497, 2),
    (498, 2), (499, 2), (500, 2), (501, 2), (502, 0), (501, 0), (500, 0), (499, 0),
    (498, 0), (497, 0), (496, 0), (495, 0), (494, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At11_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At11 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 11, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At12 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (486, 2), (487, 2), (488, 2), (489, 2),
    (490, 2), (491, 2), (492, 2), (493, 2), (493, 0), (492, 0), (491, 0), (490, 0),
    (489, 0), (488, 0), (487, 0), (486, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At12_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At12 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 12, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At13 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (478, 2), (479, 2), (480, 2), (481, 2),
    (482, 2), (483, 2), (484, 2), (485, 0), (484, 0), (483, 0), (482, 0), (481, 0),
    (480, 0), (479, 0), (478, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At13_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At13 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 13, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At14 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (471, 2), (472, 2), (473, 2), (474, 2),
    (475, 2), (476, 2), (477, 2), (477, 0), (476, 0), (475, 0), (474, 0), (473, 0),
    (472, 0), (471, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At14_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At14 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 14, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 15 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At15 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (464, 2), (465, 2), (466, 2), (467, 2),
    (468, 2), (469, 2), (470, 0), (469, 0), (468, 0), (467, 0), (466, 0), (465, 0),
    (464, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At15_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 15, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At15 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 15, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At15 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 16 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At16 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (459, 2), (460, 2), (461, 2),
    (462, 2), (463, 2), (463, 0), (462, 0), (461, 0), (460, 0), (459, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At16_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 16, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At16 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 16, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At16 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 17 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At17 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (455, 2), (456, 2), (457, 2),
    (458, 0), (457, 0), (456, 0), (455, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At17_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 17, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At17 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 17, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At17 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 18 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At18 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At18_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 18, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At18 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 18, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At18 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 19 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At19 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At19_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 19, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At19 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 19, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At19 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 02 20 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup02At20 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup02At20_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, 20, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup02At20 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, 20, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup02At20 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup block 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookupBlock02 : Fin 21 → (Fin 33 → (Fin 565 × Fin 8)) :=
  ![oneOneTwoNeighborThreeUpgradeLookup02At00, oneOneTwoNeighborThreeUpgradeLookup02At01,
    oneOneTwoNeighborThreeUpgradeLookup02At02, oneOneTwoNeighborThreeUpgradeLookup02At03,
    oneOneTwoNeighborThreeUpgradeLookup02At04, oneOneTwoNeighborThreeUpgradeLookup02At05,
    oneOneTwoNeighborThreeUpgradeLookup02At06, oneOneTwoNeighborThreeUpgradeLookup02At07,
    oneOneTwoNeighborThreeUpgradeLookup02At08, oneOneTwoNeighborThreeUpgradeLookup02At09,
    oneOneTwoNeighborThreeUpgradeLookup02At10, oneOneTwoNeighborThreeUpgradeLookup02At11,
    oneOneTwoNeighborThreeUpgradeLookup02At12, oneOneTwoNeighborThreeUpgradeLookup02At13,
    oneOneTwoNeighborThreeUpgradeLookup02At14, oneOneTwoNeighborThreeUpgradeLookup02At15,
    oneOneTwoNeighborThreeUpgradeLookup02At16, oneOneTwoNeighborThreeUpgradeLookup02At17,
    oneOneTwoNeighborThreeUpgradeLookup02At18, oneOneTwoNeighborThreeUpgradeLookup02At19,
    oneOneTwoNeighborThreeUpgradeLookup02At20]

end Freely290
