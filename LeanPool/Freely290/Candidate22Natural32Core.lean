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

/-! # Candidate 22 natural 32 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 32 computation. -/
def candidate22Natural32Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, 2], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 32 change computation. -/
def candidate22Natural32Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

/-- The finite residue data for candidate 22 natural 32. -/
def candidate22Natural32Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10440010400010400010400030400014400010,
      0x400010400000404010400010500010400010401010400010440010400010c008,
      0x1050003040001040001000001044001040401040001040007040001040101040,
      0x0010400010404010c00810400030400014401010400010400010400010c00810,
      0x400050400010400010400010400010400010c000105000504000144000104000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 32 tail data used to prove representability. -/
def candidate22Natural32Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural32Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 6
  count := 1
  changes := candidate22Natural32Change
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
  bound := 54
  rows := candidate22Natural32Rows
  rows_checked := by decide +kernel

end Freely290
