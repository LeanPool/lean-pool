/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27NormSubsetOrdinary182Via546
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion546

/-! # Candidate 27 ordinary criterion 182

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 ordinary criterion 182 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion182 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 91
    where
  good :=
    PrimeCosetLocalGood
      [5, 6, 19, 20, 24, 31, 33, 34, 41, 45, 47, 54, 59, 73, 76, 80, 83, 89] 91
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family {n} hg
    hr :=
    packedCandidate27OrdinaryCriterion546.family
      (candidate27NormSubsetOrdinary182Via546 hg) hr

end Freely290
