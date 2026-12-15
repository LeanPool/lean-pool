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

/-! # Candidate 22 natural 57 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 57 computation. -/
def candidate22Natural57Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 57 change computation. -/
def candidate22Natural57Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 14]]]

/-- The finite residue data for candidate 22 natural 57. -/
def candidate22Natural57Rows (r : Fin 588) : Fin 7 :=
  ⟨(((freelyPackedNat%[
      0x402080000c0200000040200000040200000040200000058200000040,
      0x4000000402000000002002000402000000403400000402000000402000400406,
      0x000000402100000402000000402000080402c000004020000004020000004000,
      0x00000402180000c0200a00040200000040200000240200000040200080040200,
      0x0000402000000402006000402000100402000000402000000702000c00406000,
      0x0004020000008020000004020002004020000044020000004020000004020000,
      0x0040200000080200000040200000040240000640200000050200000040400000
    ] :
            ℕ) >>>
          (3 * r.val)) %
        8) %
      7,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 57 tail data used to prove representability. -/
def candidate22Natural57Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural57Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 1358
  count := 1
  changes := candidate22Natural57Change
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
  bound := 48888
  rows := candidate22Natural57Rows
  rows_checked := by decide +kernel

end Freely290
