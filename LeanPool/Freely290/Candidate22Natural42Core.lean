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

/-! # Candidate 22 natural 42 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 42 computation. -/
def candidate22Natural42Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, -1], ![0, 0, 5, -2], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 42 change computation. -/
def candidate22Natural42Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 42. -/
def candidate22Natural42Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10840010400020400010400010400018400010,
      0x4000108000004040104000107000104000104010104000108400104000104004,
      0x1070001040001040001000001044001040402040001040005040001040101040,
      0x0010400010404010400410400010400018401010400010800010400020400410,
      0x4000504000104000104000104000104000204000107000504000184000104000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 42 tail data used to prove representability. -/
def candidate22Natural42Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural42Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 23
  count := 1
  changes := candidate22Natural42Change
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
  bound := 207
  rows := candidate22Natural42Rows
  rows_checked := by decide +kernel

end Freely290
