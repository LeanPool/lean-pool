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

/-! # Split prime 26 depth 16 d3 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 16 d 3 all mask good. -/
def splitPrime26Depth16D3AllMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth16D3.intGood z
/-- The packed integer data used for split prime 26 depth 16 d 3 all mask guard. -/
def splitPrime26Depth16D3AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 16 d 3 all mask doubled. -/
def splitPrime26Depth16D3AllMaskDoubled : ℕ :=
  0xb6da2cb69a6cb6da2cb69a6c
/-- The packed integer data used for split prime 26 depth 16 d 3 all mask required. -/
def splitPrime26Depth16D3AllMaskRequired : ℕ :=
  0xeeeeeeeeeeee

/-- The packed integer data used for split prime 26 depth 16 d 3 all mask test. -/
def splitPrime26Depth16D3AllMaskTest (j : Fin 96) : Bool :=
  (splitPrime26Depth16D3AllMaskDoubled.testBit j.val ==
      splitPrime26Depth16D3AllMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth16D3AllMaskRequired.testBit (j.val % 48) ==
      splitPrime26Depth16D3AllMaskGuard (j.val % 48))

theorem splitPrime26Depth16D3AllMaskGuard_of_squarefree (r : Fin 48)
    (hs : Squarefree (Nat.gcd r.val 48)) :
    splitPrime26Depth16D3AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime26Depth16D3AllMaskPeriod (x y : ℤ) (h : x % 48 = y % 48) :
    splitPrime26Depth16D3AllMaskGood x = splitPrime26Depth16D3AllMaskGood y :=
  splitPrime26Depth16D3.intGood_congr x y h

end Freely290
