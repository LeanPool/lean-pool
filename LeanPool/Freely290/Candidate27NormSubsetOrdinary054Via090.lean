/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PackedNormCriterionInclusion

/-! # Candidate 27 norm subset ordinary 054 via 090

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27NormSubsetOrdinary054Via090 {n : ℕ}
    (hg : PrimeCosetLocalGood [0] 9 (n : ℤ) = true) :
    packedNormResidueGood 0x5108860305 45 (n : ℤ) = true :=
  by
  apply
    packedNormResidueGood_of_periodic_subset (small := 0x1) (m := 9) (lifted :=
      0x1008040201) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  rw [packedNormResidueGood_eq [0] (by decide +kernel)]
  exact hg

end Freely290
