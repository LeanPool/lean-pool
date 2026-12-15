/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyTwoPeriodic
public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! # Candidate 22 natural 12 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 12 computation. -/
def candidate22Natural12Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, -2], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 12 change computation. -/
def candidate22Natural12Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 31], ![0, 1, 0, 5], ![0, 0, 1, 10], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 12. -/
def candidate22Natural12Rows (r : Fin 588) : Fin 10 :=
  ⟨(((freelyPackedNat%[
      0x10010300000,
      0x0200100000000100100000000100100000000100100000000120100000000100,
      0x1000000001001000000000001000300001001000000001001100000001001000,
      0x0000010010000300010020000000010010100000030010000000010010000030,
      0x0100150000000100100000000100100000000100000000000100102000000200,
      0x1000600001001000000001001000000031001000000001001000010001004000,
      0x0000010010000000030010009000010010000010010010000000010010000000,
      0x0130100002000100200000000100100000000100100000000100100000200100,
      0x1000000011001000000001001000000001004000000001001000000001001000,
      0x0000010010000000010013000000210010000000011010000000010010000000
    ] :
            ℕ) >>>
          (4 * r.val)) %
        16) %
      10,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 12 tail data used to prove representability. -/
def candidate22Natural12Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural12Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 581
  count := 1
  changes := candidate22Natural12Change
  changes_checked := by decide +kernel
  shifts := 10
  good := fun _ _ ↦ true
  good_periodic := by intros; rfl
  residue_cover := by decide +kernel
  period := 588
  period_pos := by decide
  four_dvd := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  bound := 47061
  rows := candidate22Natural12Rows
  rows_checked := by decide +kernel

end Freely290
