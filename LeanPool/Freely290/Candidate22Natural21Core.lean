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

/-! # Candidate 22 natural 21 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 21 computation. -/
def candidate22Natural21Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 21 change computation. -/
def candidate22Natural21Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 18], ![0, 1, 0, 9], ![0, 0, 1, 4], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 21. -/
def candidate22Natural21Rows (r : Fin 588) : Fin 7 :=
  ⟨(((freelyPackedNat%[
      0x40218000080200000040200000040200000040200000050200000040,
      0x2000000402000000002006000402000000402400000402000000402000c00404,
      0x000000402080000c020000004020002004034000004020000004020000004000,
      0x0000040210000080200200040200000040200000640200000040200040040600,
      0x0000402000000c0200a000402000080402000000402000000582000800404000,
      0x0004020000004020000004020001004020000024020000004020000004060000,
      0x00402000000402000000402000000402c0000440200000070200000040200000
    ] :
            ℕ) >>>
          (3 * r.val)) %
        8) %
      7,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 21 tail data used to prove representability. -/
def candidate22Natural21Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural21Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 1022
  count := 1
  changes := candidate22Natural21Change
  changes_checked := by decide +kernel
  shifts := 7
  good := fun _ _ ↦ true
  good_periodic := by intros; rfl
  residue_cover := by decide +kernel
  period := 588
  period_pos := by decide
  four_dvd := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  bound := 36792
  rows := candidate22Natural21Rows
  rows_checked := by decide +kernel

end Freely290
