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

/-! # Candidate 22 natural 41 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 41 computation. -/
def candidate22Natural41Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, 2], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 41 change computation. -/
def candidate22Natural41Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 41. -/
def candidate22Natural41Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10440010400010400020400010400014400010,
      0x4000104000008040104000205000104000104010104000104400108000104004,
      0x105000104000104000100000104400108040104000104000d040001040101040,
      0x0010400010404010400420400010400014401010400010400010400010400410,
      0x4000d04000104000104000104000108000104000205000d04000144000104000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 41 tail data used to prove representability. -/
def candidate22Natural41Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural41Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 25
  count := 1
  changes := candidate22Natural41Change
  changes_checked := by decide +kernel
  shifts := 4
  good := fun _ _ ↦ true
  good_periodic := by intros; rfl
  residue_cover := by decide +kernel
  period := 588
  period_pos := by decide
  four_dvd := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  bound := 225
  rows := candidate22Natural41Rows
  rows_checked := by decide +kernel

end Freely290
