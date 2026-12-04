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

/-! # Candidate 22 natural 52 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 52 computation. -/
def candidate22Natural52Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 52 change computation. -/
def candidate22Natural52Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 52. -/
def candidate22Natural52Rows (r : Fin 588) : Fin 3 :=
  ⟨(((freelyPackedNat%[
      0x20440010400010400010400010400018400010,
      0x4000204000004040104000105000104000108010104000204400104000104004,
      0x1050001040001080001000001044001040401040001040005040001080101040,
      0x0010400010404010400410400010400018401010400020400010400010400410,
      0x4000504000104000104000104000104000104000105000504000188000104000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      3,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 52 tail data used to prove representability. -/
def candidate22Natural52Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural52Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 26
  count := 1
  changes := candidate22Natural52Change
  changes_checked := by decide +kernel
  shifts := 3
  good := fun _ _ ↦ true
  good_periodic := by intros; rfl
  residue_cover := by decide +kernel
  period := 588
  period_pos := by decide
  four_dvd := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  bound := 104
  rows := candidate22Natural52Rows
  rows_checked := by decide +kernel

end Freely290
