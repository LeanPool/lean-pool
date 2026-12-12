/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuPrimeTable.Chunk0
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPrimeTable.Chunk1
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPrimeTable.Chunk2
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPrimeTable.Chunk3
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPrimeTable.Chunk4

/-!
# Coverage of the prime table used in the Möbius walk
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem P1470_complete : ∀ n ∈ List.range 1471, (n ∈ P1470 ↔ isPrimeSlow38 n = true) := by
  intro n hn
  have hn' := List.mem_range.1 hn
  let index := n / 64
  have hindex : index < 23 := by omega
  have hcert : checkPrimeBlock (64 * index) = true := by
    interval_cases index
    · exact primeBlock0
    · exact primeBlock1
    · exact primeBlock2
    · exact primeBlock3
    · exact primeBlock4
    · exact primeBlock5
    · exact primeBlock6
    · exact primeBlock7
    · exact primeBlock8
    · exact primeBlock9
    · exact primeBlock10
    · exact primeBlock11
    · exact primeBlock12
    · exact primeBlock13
    · exact primeBlock14
    · exact primeBlock15
    · exact primeBlock16
    · exact primeBlock17
    · exact primeBlock18
    · exact primeBlock19
    · exact primeBlock20
    · exact primeBlock21
    · exact primeBlock22
  apply checkPrimeBlock_valid hcert <;> omega

end TernaryGoldbach.Prelim.SmallMu
