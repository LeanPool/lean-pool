/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27NormSubsetOrdinary410Via4510
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion4510

/-! # Candidate 27 ordinary criterion 410

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 ordinary criterion 410 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion410 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 205
    where
  good :=
    PrimeCosetLocalGood
      [2, 8, 18, 23, 32, 33, 37, 42, 43, 57, 62, 72, 73, 77, 78, 83, 87, 92, 98, 102, 103,
        107, 113, 118, 122, 127, 128, 132, 133, 143, 148, 162, 163, 168, 172, 173, 182,
        187, 197, 203]
      205
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family {n} hg
    hr :=
    packedCandidate27OrdinaryCriterion4510.family
      (candidate27NormSubsetOrdinary410Via4510 hg) hr

end Freely290
