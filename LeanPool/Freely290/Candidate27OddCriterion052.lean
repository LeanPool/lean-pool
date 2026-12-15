/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27NormSubsetOdd052Via520
public import LeanPool.Freely290.PackedCandidate27OddCriterion520

/-! # Candidate 27 odd criterion 052

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 odd criterion 052 data used in the quadratic-form certificates. -/
def candidate27OddCriterion052 : DetSeventyFourLocalCriterion candidate27ParityMatrix 104
    where
  good := PrimeCosetLocalGood [11, 19, 59, 67, 83, 99] 104
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family {n} hg
    hr :=
    packedCandidate27OddCriterion520.family (candidate27NormSubsetOdd052Via520 hg) hr

end Freely290
