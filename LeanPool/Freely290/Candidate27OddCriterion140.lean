/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelParityGrouped280Genus0
public import LeanPool.Freely290.Candidate27KernelParityGrouped280Genus1

/-! # Candidate 27 odd criterion 140

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 odd criterion 140 data used in the quadratic-form certificates. -/
def candidate27OddCriterion140 : DetSeventyFourLocalCriterion candidate27ParityMatrix 280
    where
  good :=
    PrimeCosetLocalGood
      [3, 19, 27, 35, 43, 59, 67, 75, 83, 107, 115, 123, 131, 139, 147, 163, 171, 187,
        195, 203, 227, 243, 251, 267]
      280
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact candidate27KernelParityGrouped280Genus0_represents hg h
    · exact candidate27KernelParityGrouped280Genus1_represents hg h

end Freely290
