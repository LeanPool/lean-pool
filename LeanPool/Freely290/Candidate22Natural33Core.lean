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

/-! # Candidate 22 natural 33 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 33 computation. -/
def candidate22Natural33Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, -3], ![0, 0, 5, -1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 33 change computation. -/
def candidate22Natural33Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 2], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 33. -/
def candidate22Natural33Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10480010400010400010400010400014400010,
      0x4000204000004040104000105000104000104030104000104800104000104004,
      0x1050001040001080001000002048001040401040001040005040001040301040,
      0x0020400010404010400410400010400014803010400020400010400010400410,
      0x4000504000108000104000104000104000104000105000504000148000104000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 33 tail data used to prove representability. -/
def candidate22Natural33Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural33Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 19
  count := 1
  changes := candidate22Natural33Change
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
  bound := 171
  rows := candidate22Natural33Rows
  rows_checked := by decide +kernel

end Freely290
