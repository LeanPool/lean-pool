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

/-! # Candidate 22 natural 13 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 13 computation. -/
def candidate22Natural13Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, 0], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 13 change computation. -/
def candidate22Natural13Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 27], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 13. -/
def candidate22Natural13Rows (r : Fin 588) : Fin 10 :=
  ⟨(((freelyPackedNat%[
      0x10010200000,
      0x0100100000000100100000000100100000000100100000000110100000000100,
      0x4000000001001000000000001000200001001000000001001300000001001000,
      0x0000010010000500010010000000010010300000020010000000010010000020,
      0x0100110000000100100000000100100000000100000000000100101000000100,
      0x1000300001001000000001001000000091001000000001001000030001002000,
      0x0000010010000000020010001000010010000030010010000000010010000000,
      0x0120100001000100100000000100100000000300100000000100100000100100,
      0x1000000031001000000001001000000001002000000001001000000003001000,
      0x0000010010000000010012000000610010000000013010000000010040000000
    ] :
            ℕ) >>>
          (4 * r.val)) %
        16) %
      10,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 13 tail data used to prove representability. -/
def candidate22Natural13Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural13Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 805
  count := 1
  changes := candidate22Natural13Change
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
  bound := 65205
  rows := candidate22Natural13Rows
  rows_checked := by decide +kernel

end Freely290
