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

/-! # Candidate 22 natural 10 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 natural 10 computation. -/
def candidate22Natural10Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -2, -2], ![0, 0, 5, 4], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 natural 10 change computation. -/
def candidate22Natural10Change : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]]

/-- The finite residue data for candidate 22 natural 10. -/
def candidate22Natural10Rows (r : Fin 588) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x10440010400010400010400010400014400010,
      0x40001040000040c0104000105000108000104010204000104400104000104004,
      0x1050001040001040002000001044001040c01040001040005080001040102040,
      0x001040001040c010400410400010800014401010400010400010400010400410,
      0x4000508000104000104000104000104000104000105000504000144000204000
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

/-- The candidate 22 natural 10 tail data used to prove representability. -/
def candidate22Natural10Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural10Matrix
      oneTwoFiveNeighborTwentyTwoPeriodic
    where
  denominator := 1
  denominator_pos := by decide
  coefficient := 17
  count := 1
  changes := candidate22Natural10Change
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
  bound := 153
  rows := candidate22Natural10Rows
  rows_checked := by decide +kernel

end Freely290
