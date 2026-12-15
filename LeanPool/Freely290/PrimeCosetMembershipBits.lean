/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.SquarefreeBinaryShiftMask

/-! # Prime coset membership bits -/

@[expose] public section

namespace Freely290

/-- A bit set in the certified table gives membership of a norm residue. -/
theorem primeCosetLocalGood_of_bit {xs : List ℕ} {bits period : ℕ}
    (htable : smallExceptionMask xs = bits) (z : ℤ)
    (hit : bits.testBit ((z % (period : ℤ)).toNat) = true) :
    PrimeCosetLocalGood xs period z = true := by
  unfold PrimeCosetLocalGood
  apply List.contains_iff_mem.mpr
  rw [← htable] at hit
  exact smallExceptionMask_mem xs hit

end Freely290
