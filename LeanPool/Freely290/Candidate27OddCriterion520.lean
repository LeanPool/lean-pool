/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.C27ResidualGenus520Criterion

/-! # Candidate 27 odd criterion 520

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 odd criterion 520 data used in the quadratic-form certificates. -/
def candidate27OddCriterion520 : DetSeventyFourLocalCriterion candidate27ParityMatrix 520
    where
  good :=
    PrimeCosetLocalGood
      [3, 11, 19, 27, 43, 59, 67, 83, 91, 99, 107, 115, 123, 147, 163, 171, 187, 195, 203,
        219, 227, 243, 267, 275, 283, 291, 299, 307, 323, 331, 347, 363, 371, 379, 387,
        395, 403, 411, 427, 435, 443, 467, 475, 483, 499, 507, 515]
      520
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family := c27ResidualGenus520Criterion.family

end Freely290
