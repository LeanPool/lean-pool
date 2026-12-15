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

/-! # Candidate 22 natural 05 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 05 computation. -/
def candidate22Natural05Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -2, -3], ![0, 0, 5, 1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 05 change computation. -/
def candidate22Natural05Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 4], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 05. -/
def candidate22Natural05Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10440010800010400020400010400018400010,
      0x4000104000008040104000107000104000104010104000104400108000104004,
      0x1070001040001040001000001044001040401040002040005040001040101040,
      0x0010400010404010400410400010400018401010400010400010800010400420,
      0x4000504000104000104000104000104000104000207000504000184000104000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 05 tail data used to prove representability. -/
def candidate22Natural05Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural05Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 11
  count := 1
  changes := candidate22Natural05Change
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
  bound := 99
  rows := candidate22Natural05Rows
  rows_checked := by decide +kernel

end Freely290
