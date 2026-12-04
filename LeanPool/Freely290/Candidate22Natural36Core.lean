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

/-! # Candidate 22 natural 36 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 36 computation. -/
def candidate22Natural36Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, -4], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 36 change computation. -/
def candidate22Natural36Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 19], ![0, 1, 0, 13], ![0, 0, 1, 12], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 36. -/
def candidate22Natural36Rows (r : Fin 588) : Fin 10 :=
  ⟨(((freelyPackedNat%[
      0x10010100000,
      0x0300100000000100100000000100100000000100100000000130100000000100,
      0x2000000001001000000000001000100001001000000001001200000001001000,
      0x0000010010000100010040000000010010200000010010000000010010000010,
      0x0100130000000100100000000100100000000100000000000100103000000300,
      0x1000200001001000000001001000000061001000000001001000050001001000,
      0x0000010010000000010010003000010010000020010010000000010010000000,
      0x0110100003000100400000000100100000000200100000000100100000300100,
      0x1000000091001000000001001000000001001000000001001000000002001000,
      0x0000010010000000010011000000310010000000012010000000010020000000
    ] :
            ℕ) >>>
          (4 * r.val)) %
        16) %
      10,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 36 tail data used to prove representability. -/
def candidate22Natural36Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural36Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 721
  count := 1
  changes := candidate22Natural36Change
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
  bound := 58401
  rows := candidate22Natural36Rows
  rows_checked := by decide +kernel

end Freely290
