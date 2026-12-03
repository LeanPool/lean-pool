/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoNeighborThreeEscalationRepresentatives

/-! # Generated one one two neighbor three lookup 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup 12 00 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At00 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At00_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At00 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 0, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 01 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At01 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At01_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At01 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 1, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 02 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At02 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At02_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At02 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 2, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 03 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At03 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (455, 7),
    (456, 7), (457, 7), (458, 5), (457, 5), (456, 5), (455, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At03_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At03 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 3, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 04 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At04 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (459, 7), (460, 7), (461, 7),
    (462, 7), (463, 7), (463, 5), (462, 5), (461, 5), (460, 5), (459, 5), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At04_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At04 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 4, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 05 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At05 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (464, 7), (465, 7), (466, 7), (467, 7),
    (468, 7), (469, 7), (470, 5), (469, 5), (468, 5), (467, 5), (466, 5), (465, 5),
    (464, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At05_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At05 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 5, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 06 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At06 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (471, 7), (472, 7), (473, 7), (474, 7), (475, 7),
    (476, 7), (477, 7), (477, 5), (476, 5), (475, 5), (474, 5), (473, 5), (472, 5),
    (471, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At06_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At06 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 6, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 07 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At07 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (478, 7), (479, 7), (480, 7), (481, 7), (482, 7), (483, 7),
    (484, 7), (485, 5), (484, 5), (483, 5), (482, 5), (481, 5), (480, 5), (479, 5),
    (478, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At07_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At07 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 7, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 08 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At08 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (486, 7), (487, 7), (488, 7), (489, 7), (490, 7), (491, 7), (492, 7),
    (493, 7), (493, 5), (492, 5), (491, 5), (490, 5), (489, 5), (488, 5), (487, 5),
    (486, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At08_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At08 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 8, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 09 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At09 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (494, 7), (495, 7), (496, 7), (497, 7), (498, 7), (499, 7), (500, 7),
    (501, 7), (502, 5), (501, 5), (500, 5), (499, 5), (498, 5), (497, 5), (496, 5),
    (495, 5), (494, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At09_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At09 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 9, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 10 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At10 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (503, 6), (504, 6), (505, 6), (506, 6), (507, 6), (508, 6), (509, 6),
    (510, 6), (510, 4), (509, 4), (508, 4), (507, 4), (506, 4), (505, 4), (504, 4),
    (503, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At10_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At10 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 10, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 11 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At11 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(494, 6), (495, 6), (496, 6), (497, 6), (498, 6), (499, 6), (500, 6), (501, 6),
    (502, 4), (501, 4), (500, 4), (499, 4), (498, 4), (497, 4), (496, 4), (495, 4),
    (494, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At11_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At11 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 11, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At12 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(486, 6), (487, 6), (488, 6), (489, 6), (490, 6), (491, 6), (492, 6), (493, 6),
    (493, 4), (492, 4), (491, 4), (490, 4), (489, 4), (488, 4), (487, 4), (486, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At12_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At12 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 12, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 13 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At13 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(478, 6), (479, 6), (480, 6), (481, 6), (482, 6), (483, 6), (484, 6), (485, 4),
    (484, 4), (483, 4), (482, 4), (481, 4), (480, 4), (479, 4), (478, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At13_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At13 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 13, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 14 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At14 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(471, 6), (472, 6), (473, 6), (474, 6), (475, 6), (476, 6), (477, 6), (477, 4),
    (476, 4), (475, 4), (474, 4), (473, 4), (472, 4), (471, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At14_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At14 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 14, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 15 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At15 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(464, 6), (465, 6), (466, 6), (467, 6), (468, 6), (469, 6), (470, 4), (469, 4),
    (468, 4), (467, 4), (466, 4), (465, 4), (464, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At15_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 15, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At15 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 15, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At15 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 16 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At16 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (459, 6), (460, 6), (461, 6), (462, 6), (463, 6), (463, 4), (462, 4),
    (461, 4), (460, 4), (459, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At16_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 16, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At16 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 16, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At16 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 17 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At17 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (455, 6), (456, 6), (457, 6), (458, 4), (457, 4), (456, 4), (455, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At17_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 17, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At17 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 17, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At17 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 18 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At18 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At18_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 18, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At18 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 18, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At18 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 19 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At19 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At19_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 19, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At19 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 19, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At19 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup 12 20 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup12At20 : Fin 33 → (Fin 565 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoNeighborThreeUpgradeLookup12At20_checked :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, 20, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup12At20 k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, 20, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup12At20 k).2) =
          true :=
  by decide +kernel

/-- The one one two neighbor three upgrade lookup block 12 table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookupBlock12 : Fin 21 → (Fin 33 → (Fin 565 × Fin 8)) :=
  ![oneOneTwoNeighborThreeUpgradeLookup12At00, oneOneTwoNeighborThreeUpgradeLookup12At01,
    oneOneTwoNeighborThreeUpgradeLookup12At02, oneOneTwoNeighborThreeUpgradeLookup12At03,
    oneOneTwoNeighborThreeUpgradeLookup12At04, oneOneTwoNeighborThreeUpgradeLookup12At05,
    oneOneTwoNeighborThreeUpgradeLookup12At06, oneOneTwoNeighborThreeUpgradeLookup12At07,
    oneOneTwoNeighborThreeUpgradeLookup12At08, oneOneTwoNeighborThreeUpgradeLookup12At09,
    oneOneTwoNeighborThreeUpgradeLookup12At10, oneOneTwoNeighborThreeUpgradeLookup12At11,
    oneOneTwoNeighborThreeUpgradeLookup12At12, oneOneTwoNeighborThreeUpgradeLookup12At13,
    oneOneTwoNeighborThreeUpgradeLookup12At14, oneOneTwoNeighborThreeUpgradeLookup12At15,
    oneOneTwoNeighborThreeUpgradeLookup12At16, oneOneTwoNeighborThreeUpgradeLookup12At17,
    oneOneTwoNeighborThreeUpgradeLookup12At18, oneOneTwoNeighborThreeUpgradeLookup12At19,
    oneOneTwoNeighborThreeUpgradeLookup12At20]

end Freely290
