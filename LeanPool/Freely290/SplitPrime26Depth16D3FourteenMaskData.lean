/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime26Depth16D3
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 26 depth 16 d3 fourteen mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 16 d 3 fourteen mask good. -/
def splitPrime26Depth16D3FourteenMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth16D3.intGood z
/-- The packed integer data used for split prime 26 depth 16 d 3 fourteen mask guard. -/
def splitPrime26Depth16D3FourteenMaskGuard (r : ℕ) : Bool :=
  decide (r % 16 = 14 ∧ r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 16 d 3 fourteen mask doubled. -/
def splitPrime26Depth16D3FourteenMaskDoubled : ℕ :=
  0xb6da2cb69a6cb6da2cb69a6c
/-- The packed integer data used for split prime 26 depth 16 d 3 fourteen mask required. -/
def splitPrime26Depth16D3FourteenMaskRequired : ℕ :=
  0x400040004000

/-- The packed integer data used for split prime 26 depth 16 d 3 fourteen mask test. -/
def splitPrime26Depth16D3FourteenMaskTest (j : Fin 96) : Bool :=
  (splitPrime26Depth16D3FourteenMaskDoubled.testBit j.val ==
      splitPrime26Depth16D3FourteenMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth16D3FourteenMaskRequired.testBit (j.val % 48) ==
      splitPrime26Depth16D3FourteenMaskGuard (j.val % 48))

theorem splitPrime26Depth16D3FourteenMaskGuard_of_squarefree (r : Fin 48)
    (hs : Squarefree (Nat.gcd r.val 48)) (hz : r.val % 16 = 14) :
    splitPrime26Depth16D3FourteenMaskGuard r.val = true :=
  decide_eq_true
    ⟨hz,
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime26Depth16D3FourteenMaskPeriod (x y : ℤ) (h : x % 48 = y % 48) :
    splitPrime26Depth16D3FourteenMaskGood x = splitPrime26Depth16D3FourteenMaskGood y :=
  splitPrime26Depth16D3.intGood_congr x y h

end Freely290
