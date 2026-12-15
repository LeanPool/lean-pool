/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelParityGrouped168Genus0
public import LeanPool.Freely290.Candidate27KernelParityGrouped168Genus1

/-! # Candidate 27 odd criterion 084

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section

namespace Freely290

/-- The candidate 27 odd criterion 084 data used in the quadratic-form certificates. -/
def candidate27OddCriterion084 : DetSeventyFourLocalCriterion candidate27ParityMatrix 168 where
  good := PrimeCosetLocalGood [3, 19, 27, 35, 59, 75, 83, 115, 131, 139, 147] 168
  congr x y h := by simp only [PrimeCosetLocalGood,h]
  family hg h := by
    rcases h with h | h
    · exact candidate27KernelParityGrouped168Genus0_represents hg h
    · exact candidate27KernelParityGrouped168Genus1_represents hg h

end Freely290
