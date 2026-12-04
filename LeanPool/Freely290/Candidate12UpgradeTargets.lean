/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12KnownRegularSubformCore

/-! # Candidate 12 upgrade targets

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the candidate 12 upgrade table. -/
abbrev Candidate12UpgradeCode :=
  Fin 13 × Fin 17 × Fin 21

/-- The candidate 12 upgrade cross data used in the quadratic-form certificates. -/
def candidate12UpgradeCross (c : Candidate12UpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 6, (c.2.1.val : ℤ) - 8, (c.2.2.val : ℤ) - 10]

/-- The candidate 12 upgrade adjugate cross data used in the quadratic-form certificates. -/
def candidate12UpgradeAdjugateCross (c : Candidate12UpgradeCode) : Fin 3 → ℤ :=
  ![23 * candidate12UpgradeCross c 0 - 5 * candidate12UpgradeCross c 1 +
      3 * candidate12UpgradeCross c 2,
    -5 * candidate12UpgradeCross c 0 + 11 * candidate12UpgradeCross c 1 +
      candidate12UpgradeCross c 2,
    3 * candidate12UpgradeCross c 0 + candidate12UpgradeCross c 1 +
      7 * candidate12UpgradeCross c 2]

/-- The candidate 12 upgrade delta data used in the quadratic-form certificates. -/
def candidate12UpgradeDelta (c : Candidate12UpgradeCode) : ℤ :=
  760 - candidate12UpgradeCross c 0 * candidate12UpgradeAdjugateCross c 0 -
      candidate12UpgradeCross c 1 * candidate12UpgradeAdjugateCross c 1 -
    candidate12UpgradeCross c 2 * candidate12UpgradeAdjugateCross c 2

/-- The condition checked during replay of the candidate 12 upgrade certificate. -/
def Candidate12UpgradeValid (c : Candidate12UpgradeCode) : Prop :=
  0 < candidate12UpgradeDelta c

instance (c : Candidate12UpgradeCode) : Decidable (Candidate12UpgradeValid c) :=
  inferInstanceAs (Decidable (0 < candidate12UpgradeDelta c))

/-- The integral matrix for the candidate 12 upgrade computation. -/
def candidate12UpgradeMatrix (c : Candidate12UpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  candidate12KnownRegularMatrix (candidate12UpgradeCross c)

/-- The integral quadratic form used for candidate 12 upgrade form. -/
def candidate12UpgradeForm (c : Candidate12UpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (candidate12UpgradeMatrix c).toQuadraticForm'

theorem candidate12UpgradeForm_apply (c : Candidate12UpgradeCode) (x : Fin 4 → ℤ) :
    candidate12UpgradeForm c x =
      x 0 ^ 2 + x 0 * x 1 - x 0 * x 2 + 2 * x 1 ^ 2 - x 1 * x 2 + 3 * x 2 ^ 2 +
              10 * x 3 ^ 2 +
            candidate12UpgradeCross c 0 * x 0 * x 3 +
          candidate12UpgradeCross c 1 * x 1 * x 3 +
        candidate12UpgradeCross c 2 * x 2 * x 3 :=
  candidate12KnownRegularMatrix_apply _ _

/-- Certificate table entries 0 through 15. -/
def candidate12UpgradeOldCrossRows00 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-5, -6, 2],
    ![-5, -6, 4],
    ![-5, -4, -1],
    ![-5, -4, 5],
    ![-5, -3, 2],
    ![-5, -3, 6],
    ![-5, -3, 7],
    ![-5, -2, -2],
    ![-5, -2, -1],
    ![-5, -2, 3],
    ![-5, -1, 0],
    ![-5, -1, 6],
    ![-5, 1, 1],
    ![-5, 1, 3],
    ![-4, -7, 1],
    ![-4, -7, 2]]

/-- Certificate table entries 16 through 31. -/
def candidate12UpgradeOldCrossRows01 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -7, 3],
    ![-4, -7, 4],
    ![-4, -6, 2],
    ![-4, -6, 6],
    ![-4, -6, 7],
    ![-4, -5, -2],
    ![-4, -5, 1],
    ![-4, -5, 5],
    ![-4, -4, 8],
    ![-4, -3, -4],
    ![-4, -3, 7],
    ![-4, -2, -2],
    ![-4, -2, 6],
    ![-4, -1, -3],
    ![-4, -1, 8],
    ![-4, 0, -4]]

/-- Certificate table entries 32 through 47. -/
def candidate12UpgradeOldCrossRows02 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, 1, -1],
    ![-4, 1, 3],
    ![-4, 1, 6],
    ![-4, 2, -3],
    ![-4, 2, -2],
    ![-4, 2, 2],
    ![-4, 3, 0],
    ![-4, 3, 1],
    ![-4, 3, 2],
    ![-4, 3, 3],
    ![-3, -7, 0],
    ![-3, -7, 6],
    ![-3, -6, -3],
    ![-3, -6, 1],
    ![-3, -6, 5],
    ![-3, -5, -2]]

/-- Certificate table entries 48 through 63. -/
def candidate12UpgradeOldCrossRows03 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-3, -5, 6],
    ![-3, -4, 9],
    ![-3, -3, 8],
    ![-3, -2, 9],
    ![-3, -1, -6],
    ![-3, 0, -5],
    ![-3, 1, -6],
    ![-3, 2, -3],
    ![-3, 2, 5],
    ![-3, 3, -2],
    ![-3, 3, 2],
    ![-3, 3, 6],
    ![-3, 4, -3],
    ![-3, 4, 3],
    ![-2, -8, 1],
    ![-2, -8, 3]]

/-- Certificate table entries 64 through 79. -/
def candidate12UpgradeOldCrossRows04 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, -7, 1],
    ![-2, -7, 5],
    ![-2, -7, 6],
    ![-2, -6, -4],
    ![-2, -5, 8],
    ![-2, -4, -6],
    ![-2, -3, 9],
    ![-2, -2, 8],
    ![-2, 0, -6],
    ![-2, 1, -7],
    ![-2, 2, 8],
    ![-2, 3, -6],
    ![-2, 4, 6],
    ![-2, 5, -4],
    ![-2, 5, -3],
    ![-2, 5, 1]]

/-- Certificate table entries 80 through 95. -/
def candidate12UpgradeOldCrossRows05 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, 6, -1],
    ![-2, 6, 1],
    ![-1, -7, -3],
    ![-1, -7, -2],
    ![-1, -7, 2],
    ![-1, -6, 7],
    ![-1, -5, -6],
    ![-1, -3, -6],
    ![-1, -1, -8],
    ![-1, 0, 9],
    ![-1, 2, 7],
    ![-1, 4, 7],
    ![-1, 5, -6],
    ![-1, 6, -1],
    ![-1, 6, 3],
    ![-1, 6, 4]]

/-- Certificate table entries 96 through 111. -/
def candidate12UpgradeOldCrossRows06 : Fin 16 → (Fin 3 → ℤ) :=
  ![![0, -7, -2],
    ![0, -7, -1],
    ![0, -7, 0],
    ![0, -7, 2],
    ![0, -7, 3],
    ![0, -7, 4],
    ![0, -6, -2],
    ![0, -6, 2],
    ![0, -6, 6],
    ![0, -5, -6],
    ![0, -5, 5],
    ![0, -4, 8],
    ![0, -3, -8],
    ![0, -3, 7],
    ![0, -1, -9],
    ![0, -1, 9]]

/-- Certificate table entries 112 through 127. -/
def candidate12UpgradeOldCrossRows07 : Fin 16 → (Fin 3 → ℤ) :=
  ![![0, 0, -8],
    ![0, 0, 8],
    ![0, 1, -9],
    ![0, 1, 9],
    ![0, 3, -7],
    ![0, 3, 8],
    ![0, 4, -8],
    ![0, 5, -5],
    ![0, 5, 6],
    ![0, 6, -6],
    ![0, 6, -2],
    ![0, 6, 2],
    ![0, 7, -4],
    ![0, 7, -3],
    ![0, 7, -2],
    ![0, 7, 0]]

/-- Certificate table entries 128 through 143. -/
def candidate12UpgradeOldCrossRows08 : Fin 16 → (Fin 3 → ℤ) :=
  ![![0, 7, 1],
    ![0, 7, 2],
    ![1, -6, -4],
    ![1, -6, -3],
    ![1, -6, 1],
    ![1, -5, 6],
    ![1, -4, -7],
    ![1, -2, -7],
    ![1, 0, -9],
    ![1, 1, 8],
    ![1, 3, 6],
    ![1, 5, 6],
    ![1, 6, -7],
    ![1, 7, -2],
    ![1, 7, 2],
    ![1, 7, 3]]

/-- Certificate table entries 144 through 159. -/
def candidate12UpgradeOldCrossRows09 : Fin 16 → (Fin 3 → ℤ) :=
  ![![2, -6, -1],
    ![2, -6, 1],
    ![2, -5, -1],
    ![2, -5, 3],
    ![2, -5, 4],
    ![2, -4, -6],
    ![2, -3, 6],
    ![2, -2, -8],
    ![2, -1, 7],
    ![2, 0, 6],
    ![2, 2, -8],
    ![2, 3, -9],
    ![2, 4, 6],
    ![2, 5, -8],
    ![2, 6, 4],
    ![2, 7, -6]]

/-- Certificate table entries 160 through 175. -/
def candidate12UpgradeOldCrossRows10 : Fin 16 → (Fin 3 → ℤ) :=
  ![![2, 7, -5],
    ![2, 7, -1],
    ![2, 8, -3],
    ![2, 8, -1],
    ![3, -4, -3],
    ![3, -4, 3],
    ![3, -3, -6],
    ![3, -3, -2],
    ![3, -3, 2],
    ![3, -2, -5],
    ![3, -2, 3],
    ![3, -1, 6],
    ![3, 0, 5],
    ![3, 1, 6],
    ![3, 2, -9],
    ![3, 3, -8]]

/-- Certificate table entries 176 through 191. -/
def candidate12UpgradeOldCrossRows11 : Fin 16 → (Fin 3 → ℤ) :=
  ![![3, 4, -9],
    ![3, 5, -6],
    ![3, 5, 2],
    ![3, 6, -5],
    ![3, 6, -1],
    ![3, 6, 3],
    ![3, 7, -6],
    ![3, 7, 0],
    ![4, -3, -3],
    ![4, -3, -2],
    ![4, -3, -1],
    ![4, -3, 0],
    ![4, -2, -2],
    ![4, -2, 2],
    ![4, -2, 3],
    ![4, -1, -6]]

/-- Certificate table entries 192 through 207. -/
def candidate12UpgradeOldCrossRows12 : Fin 16 → (Fin 3 → ℤ) :=
  ![![4, -1, -3],
    ![4, -1, 1],
    ![4, 0, 4],
    ![4, 1, -8],
    ![4, 1, 3],
    ![4, 2, -6],
    ![4, 2, 2],
    ![4, 3, -7],
    ![4, 3, 4],
    ![4, 4, -8],
    ![4, 5, -5],
    ![4, 5, -1],
    ![4, 5, 2],
    ![4, 6, -7],
    ![4, 6, -6],
    ![4, 6, -2]]

/-- Certificate table entries 208 through 223. -/
def candidate12UpgradeOldCrossRows13 : Fin 16 → (Fin 3 → ℤ) :=
  ![![4, 7, -4],
    ![4, 7, -3],
    ![4, 7, -2],
    ![4, 7, -1],
    ![5, -1, -3],
    ![5, -1, -1],
    ![5, 1, -6],
    ![5, 1, 0],
    ![5, 2, -3],
    ![5, 2, 1],
    ![5, 2, 2],
    ![5, 3, -7],
    ![5, 3, -6],
    ![5, 3, -2],
    ![5, 4, -5],
    ![5, 4, 1]]

/-- Certificate table entries 224 through 239. -/
def candidate12UpgradeOldCrossRows14 : Fin 16 → (Fin 3 → ℤ) :=
  ![![5, 6, -4],
    ![5, 6, -2],
    ![-5, -3, 0],
    ![-5, -3, 4],
    ![-5, -2, 1],
    ![-5, -2, 5],
    ![-4, -6, 0],
    ![-4, -6, 4],
    ![-4, -4, -2],
    ![-4, -4, 4],
    ![-4, -4, 6],
    ![-4, -2, -4],
    ![-4, -2, 8],
    ![-4, 0, -2],
    ![-4, 0, 0],
    ![-4, 0, 6]]

/-- Certificate table entries 240 through 255. -/
def candidate12UpgradeOldCrossRows15 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, 2, 0],
    ![-4, 2, 4],
    ![-3, -6, -1],
    ![-3, -6, 7],
    ![-3, -5, -4],
    ![-3, -5, 8],
    ![-3, -4, -5],
    ![-3, -2, -5],
    ![-3, -2, -1],
    ![-3, -1, 4],
    ![-3, -1, 8],
    ![-3, 1, 8],
    ![-3, 2, -5],
    ![-3, 2, 7],
    ![-3, 3, -4],
    ![-3, 3, 4]]

/-- Certificate table entries 256 through 271. -/
def candidate12UpgradeOldCrossRows16 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, -7, -1],
    ![-2, -7, 3],
    ![-2, -6, -2],
    ![-2, -6, 0],
    ![-2, -6, 6],
    ![-2, -4, 4],
    ![-2, -4, 8],
    ![-2, -2, -6],
    ![-2, -1, -7],
    ![-2, -1, -5],
    ![-2, -1, 7],
    ![-2, -1, 9],
    ![-2, 0, 8],
    ![-2, 2, -6],
    ![-2, 2, -2],
    ![-2, 4, -4]]

/-- Certificate table entries 272 through 287. -/
def candidate12UpgradeOldCrossRows17 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, 4, 2],
    ![-2, 4, 4],
    ![-2, 5, -1],
    ![-2, 5, 3],
    ![-1, -7, 0],
    ![-1, -7, 4],
    ![-1, -6, -3],
    ![-1, -6, 3],
    ![-1, -6, 5],
    ![-1, -5, 8],
    ![-1, -3, 8],
    ![-1, -2, -7],
    ![-1, -2, 3],
    ![-1, -2, 9],
    ![-1, 1, -8],
    ![-1, 1, -2]]

/-- Certificate table entries 288 through 303. -/
def candidate12UpgradeOldCrossRows18 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-1, 1, 8],
    ![-1, 2, -7],
    ![-1, 4, -7],
    ![-1, 5, -4],
    ![-1, 5, -2],
    ![-1, 5, 4],
    ![-1, 6, -3],
    ![-1, 6, 1],
    ![0, -6, -4],
    ![0, -6, 4],
    ![0, -5, -3],
    ![0, -4, -6],
    ![0, -4, -2],
    ![0, -3, -1],
    ![0, -2, -8],
    ![0, -2, -2]]

/-- Certificate table entries 304 through 319. -/
def candidate12UpgradeOldCrossRows19 : Fin 16 → (Fin 3 → ℤ) :=
  ![![0, -2, 8],
    ![0, -1, -7],
    ![0, -1, -3],
    ![0, -1, 1],
    ![0, 0, -4],
    ![0, 0, 4],
    ![0, 1, -1],
    ![0, 1, 3],
    ![0, 1, 7],
    ![0, 2, -8],
    ![0, 2, 2],
    ![0, 2, 8],
    ![0, 3, 1],
    ![0, 4, 2],
    ![0, 4, 6],
    ![0, 5, 3]]

/-- Certificate table entries 320 through 335. -/
def candidate12UpgradeOldCrossRows20 : Fin 16 → (Fin 3 → ℤ) :=
  ![![0, 6, -4],
    ![0, 6, 4],
    ![1, -6, -1],
    ![1, -6, 3],
    ![1, -5, -4],
    ![1, -5, 2],
    ![1, -5, 4],
    ![1, -4, 7],
    ![1, -2, 7],
    ![1, -1, -8],
    ![1, -1, 2],
    ![1, -1, 8],
    ![1, 2, -9],
    ![1, 2, -3],
    ![1, 2, 7],
    ![1, 3, -8]]

/-- Certificate table entries 336 through 351. -/
def candidate12UpgradeOldCrossRows21 : Fin 16 → (Fin 3 → ℤ) :=
  ![![1, 5, -8],
    ![1, 6, -5],
    ![1, 6, -3],
    ![1, 6, 3],
    ![1, 7, -4],
    ![1, 7, 0],
    ![2, -5, -3],
    ![2, -5, 1],
    ![2, -4, -4],
    ![2, -4, -2],
    ![2, -4, 4],
    ![2, -2, 2],
    ![2, -2, 6],
    ![2, 0, -8],
    ![2, 1, -9],
    ![2, 1, -7]]

/-- Certificate table entries 352 through 367. -/
def candidate12UpgradeOldCrossRows22 : Fin 16 → (Fin 3 → ℤ) :=
  ![![2, 1, 5],
    ![2, 1, 7],
    ![2, 2, 6],
    ![2, 4, -8],
    ![2, 4, -4],
    ![2, 6, -6],
    ![2, 6, 0],
    ![2, 6, 2],
    ![2, 7, -3],
    ![2, 7, 1],
    ![3, -3, -4],
    ![3, -3, 4],
    ![3, -2, -7],
    ![3, -2, 5],
    ![3, -1, -8],
    ![3, 1, -8]]

/-- Certificate table entries 368 through 383. -/
def candidate12UpgradeOldCrossRows23 : Fin 16 → (Fin 3 → ℤ) :=
  ![![3, 1, -4],
    ![3, 2, 1],
    ![3, 2, 5],
    ![3, 4, 5],
    ![3, 5, -8],
    ![3, 5, 4],
    ![3, 6, -7],
    ![3, 6, 1],
    ![4, -2, -4],
    ![4, -2, 0],
    ![4, 0, -6],
    ![4, 0, 0],
    ![4, 0, 2],
    ![4, 2, -8],
    ![4, 2, 4],
    ![4, 4, -6]]

/-- Certificate table entries 384 through 399. -/
def candidate12UpgradeOldCrossRows24 : Fin 16 → (Fin 3 → ℤ) :=
  ![![4, 4, -4],
    ![4, 4, 2],
    ![4, 6, -4],
    ![4, 6, 0],
    ![5, 2, -5],
    ![5, 2, -1],
    ![5, 3, -4],
    ![5, 3, 0],
    ![-5, -4, 1],
    ![-5, -1, 4],
    ![-3, -7, 4],
    ![-3, 4, -1],
    ![3, -4, 1],
    ![3, 7, -4],
    ![5, 1, -4],
    ![5, 4, -1]]

/-- Certificate table entries 400 through 415. -/
def candidate12UpgradeOldCrossRows25 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, -2, -4],
    ![-2, 0, 6],
    ![-1, -3, 6],
    ![-1, -2, -5],
    ![-1, 1, 6],
    ![-1, 2, -5],
    ![0, -5, 1],
    ![0, -2, 6],
    ![0, 2, -6],
    ![0, 5, -1],
    ![1, -2, 5],
    ![1, -1, -6],
    ![1, 2, 5],
    ![1, 3, -6],
    ![2, 0, -6],
    ![2, 2, 4]]

/-- Certificate table entries 416 through 431. -/
def candidate12UpgradeOldCrossRows26 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-3, -4, 3],
    ![-3, 1, 0],
    ![3, -1, 0],
    ![3, 4, -3],
    ![-2, -3, -3],
    ![-2, 1, 5],
    ![2, -1, -5],
    ![2, 3, 3],
    ![-1, -5, 0],
    ![-1, 4, 1],
    ![1, -4, -1],
    ![1, 5, 0],
    ![-3, -2, 5],
    ![-3, -1, -2],
    ![3, 1, 2],
    ![3, 2, -5]]

/-- Certificate table entries 432 through 447. -/
def candidate12UpgradeOldCrossRows27 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, -4, -2],
    ![-2, 2, 4],
    ![2, -2, -4],
    ![2, 4, 2],
    ![0, -4, 4],
    ![0, 4, -4],
    ![-2, -7, -2],
    ![-2, 5, 4],
    ![2, -5, -4],
    ![2, 7, 2],
    ![-3, -3, -2],
    ![-3, 0, 5],
    ![3, 0, -5],
    ![3, 3, 2],
    ![0, -5, -1],
    ![0, 5, 1]]

/-- Certificate table entries 448 through 463. -/
def candidate12UpgradeOldCrossRows28 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-1, -1, 8],
    ![-1, 0, -7],
    ![1, 0, 7],
    ![1, 1, -8],
    ![-4, -3, -2],
    ![-4, -1, 6],
    ![4, 1, -6],
    ![4, 3, 2],
    ![-2, -3, 8],
    ![-2, 1, -6],
    ![2, -1, 6],
    ![2, 3, -8],
    ![-5, -4, 3],
    ![-5, -1, 2],
    ![5, 1, -2],
    ![5, 4, -3]]

/-- Certificate table entries 464 through 479. -/
def candidate12UpgradeOldCrossRows29 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -3, -3],
    ![-4, -1, 7],
    ![4, 1, -7],
    ![4, 3, 3],
    ![-3, -7, 2],
    ![-3, 4, 1],
    ![3, -4, -1],
    ![3, 7, -2],
    ![0, -5, -5],
    ![0, 5, 5],
    ![-2, -2, 4],
    ![-2, 0, -2],
    ![2, 0, 2],
    ![2, 2, -4],
    ![-1, -3, -2],
    ![-1, 2, 3]]

/-- Certificate table entries 480 through 495. -/
def candidate12UpgradeOldCrossRows30 : Fin 16 → (Fin 3 → ℤ) :=
  ![![1, -2, -3],
    ![1, 3, 2],
    ![0, -3, 3],
    ![0, 3, -3],
    ![0, -3, -4],
    ![0, 3, 4],
    ![-2, -3, 6],
    ![-2, 1, -4],
    ![2, -1, 4],
    ![2, 3, -6],
    ![0, -5, 0],
    ![0, 5, 0],
    ![0, -1, -6],
    ![0, 1, 6],
    ![-3, -4, 7],
    ![-3, 1, -4]]

/-- Certificate table entries 496 through 511. -/
def candidate12UpgradeOldCrossRows31 : Fin 16 → (Fin 3 → ℤ) :=
  ![![3, -1, 4],
    ![3, 4, -7],
    ![-3, -3, -4],
    ![-3, 0, 7],
    ![3, 0, -7],
    ![3, 3, 4],
    ![-1, -5, -4],
    ![-1, 4, 5],
    ![1, -4, -5],
    ![1, 5, 4],
    ![-2, -5, 4],
    ![-2, 3, -2],
    ![2, -3, 2],
    ![2, 5, -4],
    ![-4, -4, 0],
    ![-4, 0, 4]]

/-- Certificate table entries 512 through 527. -/
def candidate12UpgradeOldCrossRows32 : Fin 16 → (Fin 3 → ℤ) :=
  ![![4, 0, -4],
    ![4, 4, 0],
    ![-4, -3, -1],
    ![-4, -1, 5],
    ![4, 1, -5],
    ![4, 3, 1],
    ![-2, -6, 4],
    ![-2, 4, -2],
    ![2, -4, 2],
    ![2, 6, -4],
    ![-1, -6, -1],
    ![-1, 5, 2],
    ![1, -5, -2],
    ![1, 6, 1],
    ![0, -5, -4],
    ![0, 5, 4]]

/-- Certificate table entries 528 through 543. -/
def candidate12UpgradeOldCrossRows33 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -5, 6],
    ![-4, 1, -2],
    ![4, -1, 2],
    ![4, 5, -6],
    ![-2, -3, -6],
    ![-2, 1, 8],
    ![2, -1, -8],
    ![2, 3, 6],
    ![-2, -7, 0],
    ![-2, 5, 2],
    ![2, -5, -2],
    ![2, 7, 0],
    ![0, -5, 2],
    ![0, 5, -2],
    ![0, -1, 2],
    ![0, 1, -2]]

/-- Certificate table entries 544 through 559. -/
def candidate12UpgradeOldCrossRows34 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -5, 4],
    ![-4, 1, 0],
    ![4, -1, 0],
    ![4, 5, -4],
    ![-4, -3, 6],
    ![-4, -1, -2],
    ![4, 1, 2],
    ![4, 3, -6],
    ![-2, -1, -6],
    ![-2, -1, 8],
    ![2, 1, -8],
    ![2, 1, 6],
    ![-3, -2, 8],
    ![-3, -1, -5],
    ![3, 1, 5],
    ![3, 2, -8]]

/-- Certificate table entries 560 through 575. -/
def candidate12UpgradeOldCrossRows35 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-2, -4, -5],
    ![-2, 2, 7],
    ![2, -2, -7],
    ![2, 4, 5],
    ![0, -4, 7],
    ![0, 4, -7],
    ![-3, -6, 3],
    ![-3, 3, 0],
    ![3, -3, 0],
    ![3, 6, -3],
    ![-2, -5, -3],
    ![-2, 3, 5],
    ![2, -3, -5],
    ![2, 5, 3],
    ![-2, -3, -5],
    ![-2, 1, 7]]

/-- Certificate table entries 576 through 591. -/
def candidate12UpgradeOldCrossRows36 : Fin 16 → (Fin 3 → ℤ) :=
  ![![2, -1, -7],
    ![2, 3, 5],
    ![0, -6, 0],
    ![0, 6, 0],
    ![-4, -3, 1],
    ![-4, -1, 3],
    ![4, 1, -3],
    ![4, 3, -1],
    ![-3, -3, 6],
    ![-3, 0, -3],
    ![3, 0, 3],
    ![3, 3, -6],
    ![-1, -1, -6],
    ![-1, 0, 7],
    ![1, 0, -7],
    ![1, 1, 6]]

/-- Certificate table entries 592 through 607. -/
def candidate12UpgradeOldCrossRows37 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -5, 3],
    ![-4, 1, 1],
    ![4, -1, -1],
    ![4, 5, -3],
    ![-3, -4, -3],
    ![-3, 1, 6],
    ![3, -1, -6],
    ![3, 4, 3],
    ![-1, -5, 6],
    ![-1, 4, -5],
    ![1, -4, 5],
    ![1, 5, -6],
    ![-1, -4, -5],
    ![-1, 3, 6],
    ![1, -3, -6],
    ![1, 4, 5]]

/-- Certificate table entries 608 through 623. -/
def candidate12UpgradeOldCrossRows38 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-1, -4, 7],
    ![-1, 3, -6],
    ![1, -3, 6],
    ![1, 4, -7],
    ![-3, -4, 5],
    ![-3, 1, -2],
    ![3, -1, 2],
    ![3, 4, -5],
    ![-1, -5, -2],
    ![-1, 4, 3],
    ![1, -4, -3],
    ![1, 5, 2],
    ![0, -5, 3],
    ![0, 5, -3],
    ![-4, -3, 8],
    ![-4, -1, -4]]

/-- Certificate table entries 624 through 639. -/
def candidate12UpgradeOldCrossRows39 : Fin 16 → (Fin 3 → ℤ) :=
  ![![4, 1, 4],
    ![4, 3, -8],
    ![-4, -5, -1],
    ![-4, 1, 5],
    ![4, -1, -5],
    ![4, 5, 1],
    ![0, -3, -7],
    ![0, 3, 7],
    ![-2, -5, 6],
    ![-2, 3, -4],
    ![2, -3, 4],
    ![2, 5, -6],
    ![0, -3, -6],
    ![0, 3, 6],
    ![-2, -5, -4],
    ![-2, 3, 6]]

/-- Certificate table entries 640 through 655. -/
def candidate12UpgradeOldCrossRows40 : Fin 16 → (Fin 3 → ℤ) :=
  ![![2, -3, -6],
    ![2, 5, 4],
    ![-2, -7, 2],
    ![-2, 5, 0],
    ![2, -5, 0],
    ![2, 7, -2],
    ![0, -5, 6],
    ![0, 5, -6],
    ![-4, -3, 4],
    ![-4, -1, 0],
    ![4, 1, 0],
    ![4, 3, -4],
    ![-2, -5, -2],
    ![-2, 3, 4],
    ![2, -3, -4],
    ![2, 5, 2]]

/-- Certificate table entries 656 through 671. -/
def candidate12UpgradeOldCrossRows41 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -3, 2],
    ![-4, -1, 2],
    ![4, 1, -2],
    ![4, 3, -2],
    ![-2, -3, -4],
    ![-2, 1, 6],
    ![2, -1, -6],
    ![2, 3, 4],
    ![0, -3, 6],
    ![0, 3, -6],
    ![-4, -3, 0],
    ![-4, -1, 4],
    ![4, 1, -4],
    ![4, 3, 0],
    ![0, -5, 4],
    ![0, 5, -4]]

/-- Certificate table entries 672 through 687. -/
def candidate12UpgradeOldCrossRows42 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-4, -2, -1],
    ![-4, -2, 5],
    ![-3, -5, -1],
    ![-3, -5, 5],
    ![-3, 2, -2],
    ![-3, 2, 4],
    ![3, -2, -4],
    ![3, -2, 2],
    ![3, 5, -5],
    ![3, 5, 1],
    ![4, 2, -5],
    ![4, 2, 1],
    ![-2, -5, 7],
    ![-2, 3, -5],
    ![2, -3, 5],
    ![2, 5, -7]]

/-- Certificate table entries 688 through 703. -/
def candidate12UpgradeOldCrossRows43 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-3, -2, 7],
    ![-3, -1, -4],
    ![-2, -4, -4],
    ![-2, 2, 6],
    ![0, -4, 6],
    ![0, 4, -6],
    ![2, -2, -6],
    ![2, 4, 4],
    ![3, 1, 4],
    ![3, 2, -7],
    ![-4, -2, 2],
    ![-3, -5, 2],
    ![-3, 2, 1],
    ![0, -3, -5],
    ![0, 3, 5],
    ![3, -2, -1]]

/-- Certificate table entries 704 through 719. -/
def candidate12UpgradeOldCrossRows44 : Fin 16 → (Fin 3 → ℤ) :=
  ![![3, 5, -2],
    ![4, 2, -2],
    ![-1, -1, 6],
    ![-1, 0, -5],
    ![1, 0, 5],
    ![1, 1, -6],
    ![-1, -4, 1],
    ![-1, 3, 0],
    ![1, -3, 0],
    ![1, 4, -1],
    ![-2, -1, 1],
    ![2, 1, -1],
    ![0, 0, 0],
    ![-5, -4, 0],
    ![-5, -1, 5],
    ![-3, -7, 5]]

/-- Certificate table entries 720 through 735. -/
def candidate12UpgradeOldCrossRows45 : Fin 16 → (Fin 3 → ℤ) :=
  ![![-3, 4, -2],
    ![-2, -2, -7],
    ![-2, 0, 9],
    ![-1, -3, 9],
    ![-1, 2, -8],
    ![1, -2, 8],
    ![1, 3, -9],
    ![2, 0, -9],
    ![2, 2, 7],
    ![3, -4, 2],
    ![3, 7, -5],
    ![5, 1, -5],
    ![5, 4, 0],
    ![0, -1, -8],
    ![0, 1, 8],
    ![0, -5, -2]]

/-- Certificate table entries 736 through 750. -/
def candidate12UpgradeOldCrossRows46 : Fin 15 → (Fin 3 → ℤ) :=
  ![![0, 5, 2],
    ![-3, -3, -1],
    ![-3, 0, 4],
    ![3, 0, -4],
    ![3, 3, 1],
    ![-2, -3, 4],
    ![-2, 1, -2],
    ![2, -1, 2],
    ![2, 3, -4],
    ![-1, -2, -2],
    ![-1, 1, 3],
    ![0, -2, 3],
    ![0, 2, -3],
    ![1, -1, -3],
    ![1, 2, 2]]

/-- The candidate 12 upgrade old cross data used in the quadratic-form certificates. -/
def candidate12UpgradeOldCross (i : Fin 751) : Fin 3 → ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows00
            candidate12UpgradeOldCrossRows01)
          (Fin.append
            candidate12UpgradeOldCrossRows02
            (Fin.append
              candidate12UpgradeOldCrossRows03
              candidate12UpgradeOldCrossRows04)))
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows05
            (Fin.append
              candidate12UpgradeOldCrossRows06
              candidate12UpgradeOldCrossRows07))
          (Fin.append
            candidate12UpgradeOldCrossRows08
            (Fin.append
              candidate12UpgradeOldCrossRows09
              candidate12UpgradeOldCrossRows10))))
      (Fin.append
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows11
            (Fin.append
              candidate12UpgradeOldCrossRows12
              candidate12UpgradeOldCrossRows13))
          (Fin.append
            candidate12UpgradeOldCrossRows14
            (Fin.append
              candidate12UpgradeOldCrossRows15
              candidate12UpgradeOldCrossRows16)))
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows17
            (Fin.append
              candidate12UpgradeOldCrossRows18
              candidate12UpgradeOldCrossRows19))
          (Fin.append
            candidate12UpgradeOldCrossRows20
            (Fin.append
              candidate12UpgradeOldCrossRows21
              candidate12UpgradeOldCrossRows22)))))
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows23
            (Fin.append
              candidate12UpgradeOldCrossRows24
              candidate12UpgradeOldCrossRows25))
          (Fin.append
            candidate12UpgradeOldCrossRows26
            (Fin.append
              candidate12UpgradeOldCrossRows27
              candidate12UpgradeOldCrossRows28)))
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows29
            (Fin.append
              candidate12UpgradeOldCrossRows30
              candidate12UpgradeOldCrossRows31))
          (Fin.append
            candidate12UpgradeOldCrossRows32
            (Fin.append
              candidate12UpgradeOldCrossRows33
              candidate12UpgradeOldCrossRows34))))
      (Fin.append
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows35
            (Fin.append
              candidate12UpgradeOldCrossRows36
              candidate12UpgradeOldCrossRows37))
          (Fin.append
            candidate12UpgradeOldCrossRows38
            (Fin.append
              candidate12UpgradeOldCrossRows39
              candidate12UpgradeOldCrossRows40)))
        (Fin.append
          (Fin.append
            candidate12UpgradeOldCrossRows41
            (Fin.append
              candidate12UpgradeOldCrossRows42
              candidate12UpgradeOldCrossRows43))
          (Fin.append
            candidate12UpgradeOldCrossRows44
            (Fin.append
              candidate12UpgradeOldCrossRows45
              candidate12UpgradeOldCrossRows46)))))) i

/-- The candidate 12 upgrade old target data used in the quadratic-form certificates. -/
def candidate12UpgradeOldTarget (i : Fin 751) : Matrix (Fin 4) (Fin 4) ℤ :=
  candidate12KnownRegularMatrix (candidate12UpgradeOldCross i)

/-- Certificate table entries 0 through 7. -/
def candidate12UpgradeFrontierTargetRows00 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 5], ![0, 0, 0, 10]],
    ![![1, 1, -1, -5], ![0, 2, -1, -4], ![0, 0, 3, 4], ![0, 0, 0, 10]],
    ![![1, 1, -1, -5], ![0, 2, -1, -4], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -7], ![0, 0, 3, 4], ![0, 0, 0, 10]],
    ![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -5], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -4], ![0, 0, 3, -1], ![0, 0, 0, 10]]]

/-- Certificate table entries 8 through 15. -/
def candidate12UpgradeFrontierTargetRows01 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -3], ![0, 2, -1, -6], ![0, 0, 3, 4], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -5], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -4], ![0, 0, 3, 5], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -6], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -3], ![0, 0, 3, 5], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -4], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -4], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -4], ![0, 0, 3, 2], ![0, 0, 0, 10]]]

/-- Certificate table entries 16 through 23. -/
def candidate12UpgradeFrontierTargetRows02 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, -2], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -1], ![0, 0, 3, 7], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -2], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -2], ![0, 0, 3, 7], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -3], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -4], ![0, 2, -1, -2], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, 4], ![0, 0, 0, 10]]]

/-- Certificate table entries 24 through 31. -/
def candidate12UpgradeFrontierTargetRows03 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -2], ![0, 2, -1, -5], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -5], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -5], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -5], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, 4], ![0, 0, 0, 10]]]

/-- Certificate table entries 32 through 39. -/
def candidate12UpgradeFrontierTargetRows04 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -2], ![0, 0, 3, 4], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, -2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -2], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -2], ![0, 0, 3, 3], ![0, 0, 0, 10]]]

/-- Certificate table entries 40 through 47. -/
def candidate12UpgradeFrontierTargetRows05 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, 0], ![0, 2, -1, -3], ![0, 0, 3, 4], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -4], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -2], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -3], ![0, 2, -1, -2], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, 5], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, -4], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -4], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, -1], ![0, 0, 0, 10]]]

/-- Certificate table entries 48 through 55. -/
def candidate12UpgradeFrontierTargetRows06 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -1], ![0, 0, 3, -2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -2], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -3], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -2], ![0, 0, 3, 3], ![0, 0, 0, 10]]]

/-- Certificate table entries 56 through 63. -/
def candidate12UpgradeFrontierTargetRows07 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -2], ![0, 2, -1, -1], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -3], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -3], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -2], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -2], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -2], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -2], ![0, 2, -1, -1], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, -2], ![0, 0, 0, 10]]]

/-- Certificate table entries 64 through 71. -/
def candidate12UpgradeFrontierTargetRows08 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, 3], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, 2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -1], ![0, 0, 3, -2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, 2], ![0, 0, 0, 10]]]

/-- Certificate table entries 72 through 77. -/
def candidate12UpgradeFrontierTargetRows09 : Fin 6 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 1, -1, 0], ![0, 2, -1, 0], ![0, 0, 3, -2], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, -1], ![0, 2, -1, -1], ![0, 0, 3, 1], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -1], ![0, 0, 3, -1], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, -1], ![0, 0, 3, 0], ![0, 0, 0, 10]],
    ![![1, 1, -1, 0], ![0, 2, -1, 0], ![0, 0, 3, -1], ![0, 0, 0, 10]]]

/-- The candidate 12 upgrade frontier target data used in the quadratic-form certificates. -/
def candidate12UpgradeFrontierTarget (i : Fin 78) : Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate12UpgradeFrontierTargetRows00
        candidate12UpgradeFrontierTargetRows01)
      (Fin.append
        candidate12UpgradeFrontierTargetRows02
        (Fin.append
          candidate12UpgradeFrontierTargetRows03
          candidate12UpgradeFrontierTargetRows04)))
    (Fin.append
      (Fin.append
        candidate12UpgradeFrontierTargetRows05
        candidate12UpgradeFrontierTargetRows06)
      (Fin.append
        candidate12UpgradeFrontierTargetRows07
        (Fin.append
          candidate12UpgradeFrontierTargetRows08
          candidate12UpgradeFrontierTargetRows09)))) i

/-- The supplied integer witnesses for candidate 12 upgrade. -/
abbrev Candidate12UpgradeWitness :=
  (Fin 23 × Matrix (Fin 4) (Fin 3) ℤ) ⊕ (Fin 751 ⊕ (Fin 78 × Matrix (Fin 4) (Fin 4) ℤ))

/-- The condition checked during replay of the candidate 12 upgrade subform certificate. -/
def candidate12UpgradeSubformCheck (c : Candidate12UpgradeCode)
    (w : Candidate12UpgradeWitness) : Bool :=
  match w with
  | .inl (i, T) =>
    matrixSubformCheck (candidate12UpgradeMatrix c) (candidate12KnownRegularTarget i) T
  | .inr (.inl i) =>
    decide (∀ k : Fin 3, candidate12UpgradeCross c k = candidate12UpgradeOldCross i k)
  | .inr (.inr (i, T)) =>
    matrixSubformCheck (candidate12UpgradeMatrix c) (candidate12UpgradeFrontierTarget i) T

end Freely290
