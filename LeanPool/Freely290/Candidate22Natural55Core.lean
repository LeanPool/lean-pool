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

/-! # Candidate 22 natural 55 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 55 computation. -/
def candidate22Natural55Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -3], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 55 change computation. -/
def candidate22Natural55Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 6], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 55. -/
def candidate22Natural55Rows (r : Fin 588) : Fin 7 :=
  ⟨(((freelyPackedNat%[
      0x40210000040200000040200000040200000040200000048200000040,
      0x6000000402000000002004000402000000402c00000402000000402001400402,
      0x0000004021800008020000004020001004024000004020000004020000004000,
      0x0000040230000040200600040200000040200000a402000000402000c0040400,
      0x0000402000000802002000402000200402000000402000000502000400402000,
      0x000402000000c020000004020000804020000064020000004020000004040000,
      0x00402000000c0200000040200000040280000240200000058200000040600000
    ] :
            ℕ) >>>
          (3 * r.val)) %
        8) %
      7,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 55 tail data used to prove representability. -/
def candidate22Natural55Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural55Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 1246
  count := 1
  changes := candidate22Natural55Change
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
  bound := 44856
  rows := candidate22Natural55Rows
  rows_checked := by decide +kernel

end Freely290
