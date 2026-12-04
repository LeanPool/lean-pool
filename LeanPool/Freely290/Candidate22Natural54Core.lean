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

/-! # Candidate 22 natural 54 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 54 computation. -/
def candidate22Natural54Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -7], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 54 change computation. -/
def candidate22Natural54Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 54. -/
def candidate22Natural54Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10440020400010400010400010400018400010,
      0x4000104000004040104000105000104000104010108000104400204000104004,
      0x1070001040001040001000001048001040401040001040005040001040101080,
      0x001040001040c01040041040001040001c402010400010400030400010400810,
      0x400050400010400010400010400010400010400010500090400018400010c000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 54 tail data used to prove representability. -/
def candidate22Natural54Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural54Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 14
  count := 1
  changes := candidate22Natural54Change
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
  bound := 126
  rows := candidate22Natural54Rows
  rows_checked := by decide +kernel

end Freely290
