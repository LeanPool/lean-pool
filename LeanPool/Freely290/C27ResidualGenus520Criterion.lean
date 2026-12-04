/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.C27ResidualGenus520Donor140
public import LeanPool.Freely290.C27ResidualGenus520Member0
public import LeanPool.Freely290.C27ResidualGenus520Member1

/-! # C27 residual genus 520 criterion

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the c 27 residual genus 520 criterion genus certificate.
-/
def c27ResidualGenus520Criterion :
    DetSeventyFourLocalCriterion candidate27ParityMatrix 520
    where
  good :=
    PrimeCosetLocalGood
      [3, 11, 19, 27, 43, 59, 67, 83, 91, 99, 107, 115, 123, 147, 163, 171, 187, 195, 203,
        219, 227, 243, 267, 275, 283, 291, 299, 307, 323, 331, 347, 363, 371, 379, 387,
        395, 403, 411, 427, 435, 443, 467, 475, 483, 499, 507, 515]
      520
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases c27ResidualGenus520_norm_split hg with ha | hb
    · exact packedCandidate27OddCriterion140.family ha h
    · rcases h with h | h
      · exact c27ResidualGenus520Member0_represents hb h
      · exact c27ResidualGenus520Member1_represents hb h

end Freely290
