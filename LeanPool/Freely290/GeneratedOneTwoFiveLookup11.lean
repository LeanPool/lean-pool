/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveEscalationRepresentatives

/-! # Generated one two five lookup 11

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five upgrade lookup 11 00 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At00 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At00 k).1))
            (oneTwoFiveUpgradeMatrix (11, 0, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 01 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At01 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At01 k).1))
            (oneTwoFiveUpgradeMatrix (11, 1, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 02 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At02 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At02 k).1))
            (oneTwoFiveUpgradeMatrix (11, 2, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 03 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At03 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (515, 4), (514, 4), (513, 4), (512, 5), (513, 5), (514, 5), (515, 5), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At03 k).1))
            (oneTwoFiveUpgradeMatrix (11, 3, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 04 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At04 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (511, 4),
    (510, 4), (509, 4), (508, 4), (507, 4), (506, 5), (507, 5), (508, 5), (509, 5),
    (510, 5), (511, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup11At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At04 k).1))
            (oneTwoFiveUpgradeMatrix (11, 4, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 05 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At05 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (505, 4), (504, 4), (503, 4),
    (502, 4), (501, 4), (500, 4), (499, 4), (498, 5), (499, 5), (500, 5), (501, 5),
    (502, 5), (503, 5), (504, 5), (505, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At05 k).1))
            (oneTwoFiveUpgradeMatrix (11, 5, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 06 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At06 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (497, 4), (496, 4), (495, 4),
    (494, 4), (493, 4), (492, 4), (491, 4), (490, 4), (489, 5), (490, 5), (491, 5),
    (492, 5), (493, 5), (494, 5), (495, 5), (496, 5), (497, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At06 k).1))
            (oneTwoFiveUpgradeMatrix (11, 6, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 07 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At07 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (488, 4), (487, 4), (486, 4),
    (485, 4), (484, 4), (483, 4), (482, 4), (481, 4), (480, 5), (481, 5), (482, 5),
    (483, 5), (484, 5), (485, 5), (486, 5), (487, 5), (488, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At07 k).1))
            (oneTwoFiveUpgradeMatrix (11, 7, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 08 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At08 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (479, 6), (478, 6), (477, 6),
    (476, 6), (475, 6), (474, 6), (473, 6), (472, 6), (471, 7), (472, 7), (473, 7),
    (474, 7), (475, 7), (476, 7), (477, 7), (478, 7), (479, 7), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At08 k).1))
            (oneTwoFiveUpgradeMatrix (11, 8, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 09 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At09 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (488, 6), (487, 6), (486, 6),
    (485, 6), (484, 6), (483, 6), (482, 6), (481, 6), (480, 7), (481, 7), (482, 7),
    (483, 7), (484, 7), (485, 7), (486, 7), (487, 7), (488, 7), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At09 k).1))
            (oneTwoFiveUpgradeMatrix (11, 9, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 10 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At10 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (497, 6), (496, 6), (495, 6),
    (494, 6), (493, 6), (492, 6), (491, 6), (490, 6), (489, 7), (490, 7), (491, 7),
    (492, 7), (493, 7), (494, 7), (495, 7), (496, 7), (497, 7), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At10 k).1))
            (oneTwoFiveUpgradeMatrix (11, 10, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 11 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At11 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (505, 6), (504, 6), (503, 6),
    (502, 6), (501, 6), (500, 6), (499, 6), (498, 7), (499, 7), (500, 7), (501, 7),
    (502, 7), (503, 7), (504, 7), (505, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At11 k).1))
            (oneTwoFiveUpgradeMatrix (11, 11, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 12 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At12 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (511, 6),
    (510, 6), (509, 6), (508, 6), (507, 6), (506, 7), (507, 7), (508, 7), (509, 7),
    (510, 7), (511, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup11At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At12 k).1))
            (oneTwoFiveUpgradeMatrix (11, 12, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 13 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At13 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (515, 6), (514, 6), (513, 6), (512, 7), (513, 7), (514, 7), (515, 7), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At13 k).1))
            (oneTwoFiveUpgradeMatrix (11, 13, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 14 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At14 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At14 k).1))
            (oneTwoFiveUpgradeMatrix (11, 14, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 15 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At15 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At15 k).1))
            (oneTwoFiveUpgradeMatrix (11, 15, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 11 16 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup11At16 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup11At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup11At16 k).1))
            (oneTwoFiveUpgradeMatrix (11, 16, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup11At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup block 11 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookupBlock11 : Fin 17 → (Fin 29 → (Fin 530 × Fin 8)) :=
  ![oneTwoFiveUpgradeLookup11At00, oneTwoFiveUpgradeLookup11At01,
    oneTwoFiveUpgradeLookup11At02, oneTwoFiveUpgradeLookup11At03,
    oneTwoFiveUpgradeLookup11At04, oneTwoFiveUpgradeLookup11At05,
    oneTwoFiveUpgradeLookup11At06, oneTwoFiveUpgradeLookup11At07,
    oneTwoFiveUpgradeLookup11At08, oneTwoFiveUpgradeLookup11At09,
    oneTwoFiveUpgradeLookup11At10, oneTwoFiveUpgradeLookup11At11,
    oneTwoFiveUpgradeLookup11At12, oneTwoFiveUpgradeLookup11At13,
    oneTwoFiveUpgradeLookup11At14, oneTwoFiveUpgradeLookup11At15,
    oneTwoFiveUpgradeLookup11At16]

end Freely290
