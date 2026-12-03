/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32MultiplierRow
public import LeanPool.Freely290.RegularTernaryNeighborPeriodic

/-! # Candidate 32 multiplier 413 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 32 multiplier 413 sub computation. -/
def candidate32Multiplier413SubMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![3, 0, 0, -3], ![0, 6, -3, -9], ![0, 0, 15, -9], ![0, 0, 0, 39]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate32Multiplier413SubChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 1, 7, -2], ![1, -2, 1, -47], ![1, -2, 1, 13], ![-1, -1, 2, -4]],
    ![![1, 1, -9, -2], ![1, -2, 0, -47], ![1, -2, 0, 13], ![-1, -1, 0, -4]],
    ![![1, -1, 8, -2], ![1, 2, -1, -47], ![1, 2, -1, 13], ![-1, 1, 1, -4]],
    ![![1, -1, -8, -2], ![1, 2, -2, -47], ![1, 2, -2, 13], ![-1, 1, -1, -4]],
    ![![1, 1, 2, -68], ![1, -2, -4, -23], ![1, -2, 2, 1], ![-1, -1, 1, -10]],
    ![![1, 1, 2, 68], ![1, -2, -4, 23], ![1, -2, 2, -1], ![-1, -1, 1, 10]],
    ![![1, 1, -4, -68], ![1, -2, 5, -23], ![1, -2, -1, 1], ![-1, -1, 1, -10]],
    ![![1, 1, -4, 68], ![1, -2, 5, 23], ![1, -2, -1, -1], ![-1, -1, 1, 10]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate32Multiplier413SubChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, -1, 3, -68], ![1, 2, -6, -23], ![1, 2, 0, 1], ![-1, 1, 0, -10]],
    ![![1, -1, 3, 68], ![1, 2, -6, 23], ![1, 2, 0, -1], ![-1, 1, 0, 10]],
    ![![1, -1, -3, -68], ![1, 2, 3, -23], ![1, 2, -3, 1], ![-1, 1, 0, -10]],
    ![![1, -1, -3, 68], ![1, 2, 3, 23], ![1, 2, -3, -1], ![-1, 1, 0, 10]],
    ![![1, 2, 1, -65], ![-2, 2, 4, 16], ![1, 2, -2, 13], ![-1, 1, -1, -4]],
    ![![1, 2, 1, 65], ![-2, 2, 4, -16], ![1, 2, -2, -13], ![-1, 1, -1, 4]],
    ![![1, 2, -4, -65], ![-2, 2, -4, 16], ![1, 2, -1, 13], ![-1, 1, 1, -4]],
    ![![1, 2, -4, 65], ![-2, 2, -4, -16], ![1, 2, -1, -13], ![-1, 1, 1, 4]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate32Multiplier413SubChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, -2, 3, -65], ![-2, -2, 6, 16], ![1, -2, 0, 13], ![-1, -1, 0, -4]],
    ![![1, -2, 3, 65], ![-2, -2, 6, -16], ![1, -2, 0, -13], ![-1, -1, 0, 4]],
    ![![1, -2, -2, -65], ![-2, -2, -2, 16], ![1, -2, 1, 13], ![-1, -1, 2, -4]],
    ![![1, -2, -2, 65], ![-2, -2, -2, -16], ![1, -2, 1, -13], ![-1, -1, 2, 4]],
    ![![1, 3, 4, -26], ![-2, 3, -2, 19], ![-2, 0, 1, -20], ![-1, 0, 2, 11]],
    ![![1, 3, 4, 26], ![-2, 3, -2, -19], ![-2, 0, 1, 20], ![-1, 0, 2, -11]],
    ![![1, 3, -8, -26], ![-2, 3, 1, 19], ![-2, 0, 1, -20], ![-1, 0, -1, 11]],
    ![![1, 3, -8, 26], ![-2, 3, 1, -19], ![-2, 0, 1, 20], ![-1, 0, -1, -11]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate32Multiplier413SubChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, -3, 7, -26], ![-2, -3, 1, 19], ![-2, 0, 1, -20], ![-1, 0, 2, 11]],
    ![![1, -3, 7, 26], ![-2, -3, 1, -19], ![-2, 0, 1, 20], ![-1, 0, 2, -11]],
    ![![1, -3, -5, -26], ![-2, -3, 4, 19], ![-2, 0, 1, -20], ![-1, 0, -1, 11]],
    ![![1, -3, -5, 26], ![-2, -3, 4, -19], ![-2, 0, 1, 20], ![-1, 0, -1, -11]],
    ![![3, 2, 3, -23], ![-3, 2, 3, -5], ![0, 2, -3, -8], ![0, 1, 0, 17]],
    ![![3, 2, 3, 23], ![-3, 2, 3, 5], ![0, 2, -3, 8], ![0, 1, 0, -17]],
    ![![3, 2, -8, -23], ![-3, 2, -2, -5], ![0, 2, 1, -8], ![0, 1, -1, 17]],
    ![![3, 2, -8, 23], ![-3, 2, -2, 5], ![0, 2, 1, 8], ![0, 1, -1, -17]]]

/-- The change-of-basis matrices at indices 32 through 35. -/
def candidate32Multiplier413SubChangesPart04 : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, -2, 5, -23], ![-3, -2, 5, -5], ![0, -2, -1, -8], ![0, -1, 1, 17]],
    ![![3, -2, 5, 23], ![-3, -2, 5, 5], ![0, -2, -1, 8], ![0, -1, 1, -17]],
    ![![3, -2, -6, -23], ![-3, -2, 0, -5], ![0, -2, 3, -8], ![0, -1, 0, 17]],
    ![![3, -2, -6, 23], ![-3, -2, 0, 5], ![0, -2, 3, 8], ![0, -1, 0, -17]]]

/-- The candidate 32 multiplier 413 sub changes data used in the quadratic-form certificates. -/
def candidate32Multiplier413SubChanges (i : Fin 36) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate32Multiplier413SubChangesPart00
      candidate32Multiplier413SubChangesPart01)
    (Fin.append
      candidate32Multiplier413SubChangesPart02
      (Fin.append
        candidate32Multiplier413SubChangesPart03
        candidate32Multiplier413SubChangesPart04))) i

theorem candidate32Multiplier413SubChanges_checked :
    ∀ i : Fin 36,
      scaledMatrixTransferCheck candidate32Multiplier413SubMatrix
          (scaledTernaryPlusMatrix (oneOneFiveNeighborMatrix) 1 210)
          (candidate32Multiplier413SubChanges i) 9 =
        true :=
  by decide +kernel

/-- The candidate 32 multiplier 413 sub good data used in the quadratic-form certificates. -/
def candidate32Multiplier413SubGood (w : Fin 19) (n : ℤ) : Bool :=
  decide ((w.val, n % 9) ∈ ([(0, 3), (2, 6), (4, 6), (18, 3)] : List (ℕ × ℤ)))

theorem candidate32Multiplier413SubGood_periodic (w : Fin 19) (n : ℤ) :
    candidate32Multiplier413SubGood w (n % 9) = candidate32Multiplier413SubGood w n := by
  simp only [candidate32Multiplier413SubGood, Int.emod_emod]

end Freely290
