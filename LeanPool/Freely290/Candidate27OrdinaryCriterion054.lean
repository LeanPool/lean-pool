/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27NormSubsetOrdinary054Via090
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion090

/-! # Candidate 27 ordinary criterion 054

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 ordinary criterion 054 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion054 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 9
    where
  good := PrimeCosetLocalGood [0] 9
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family {n} hg
    hr :=
    packedCandidate27OrdinaryCriterion090.family
      (candidate27NormSubsetOrdinary054Via090 hg) hr

end Freely290
