/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1

/-! # Candidate 27 ordinary criterion 4930

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 4930 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion4930 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 2465
    where
  good :=
    PrimeCosetLocalGood
      candidate27KernelGrouped4930Genus1AcceptedResidues
      2465
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact h
    · exact candidate27KernelGrouped4930Genus1_represents hg h

end Freely290
