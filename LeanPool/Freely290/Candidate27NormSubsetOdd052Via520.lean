/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedNormCriterionInclusion

/-! # Candidate 27 norm subset odd 052 via 520

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

theorem candidate27NormSubsetOdd052Via520 {n : ℕ}
    (hg : PrimeCosetLocalGood [11, 19, 59, 67, 83, 99] 104 (n : ℤ) = true) :
    packedNormResidueGood
        freelyPackedNat%[
            0x8,
            0x0808000808080000080808000808080808080800080008080008080808080800,
            0x0008000808000808080008080008000008080808080800080800080008080808
          ]
        520 (n : ℤ) =
      true :=
  by
  apply
    packedNormResidueGood_of_periodic_subset (small := 0x8000800080800000000080800) (m :=
      104) (lifted :=
      freelyPackedNat%[
          0x8,
          0x0008000808000000000808000800080008080000000008080008000800080800,
          0x0000000808000800080008080000000008080008000800080800000000080800
        ])
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  rw [packedNormResidueGood_eq [11, 19, 59, 67, 83, 99] (by decide +kernel)]
  exact hg

end Freely290
