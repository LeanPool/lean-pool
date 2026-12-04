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

/-! # Candidate 22 natural 43 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 43 computation. -/
def candidate22Natural43Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, -1], ![0, 0, 5, -1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 43 change computation. -/
def candidate22Natural43Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 12], ![0, 1, 0, 6], ![0, 0, 1, 5], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 43. -/
def candidate22Natural43Rows (r : Fin 588) : Fin 10 :=
  ⟨(((freelyPackedNat%[
      0x10010100000,
      0x0400100000000100100000000100100000000100100000000130100000000100,
      0x2000000001001000000000001000100001001000000001001900000001001000,
      0x0000010010000100010030000000010010200000010010000000010010000010,
      0x0100130000000100100000000100100000000100000000000100103000000400,
      0x1000500001001000000001001000000011001000000001001000020001001000,
      0x0000010010000000010010003000010010000020010010000000010010000000,
      0x0160100003000100300000000100100000000200100000000100100000400100,
      0x1000000021001000000001001000000001001000000001001000000002001000,
      0x0000010010000000010016000000310010000000012010000000010020000000
    ] :
            ℕ) >>>
          (4 * r.val)) %
        16) %
      10,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 43 tail data used to prove representability. -/
def candidate22Natural43Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural43Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 1211
  count := 1
  changes := candidate22Natural43Change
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
  bound := 98091
  rows := candidate22Natural43Rows
  rows_checked := by decide +kernel

end Freely290
