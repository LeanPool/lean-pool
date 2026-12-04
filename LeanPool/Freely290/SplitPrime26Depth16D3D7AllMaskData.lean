/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime26Depth16D3D7
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 26 depth 16 d3 d7 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 all mask good. -/
def splitPrime26Depth16D3D7AllMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth16D3D7.intGood z
/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 all mask guard. -/
def splitPrime26Depth16D3D7AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 all mask doubled. -/
def splitPrime26Depth16D3D7AllMaskDoubled : ℕ :=
  freelyPackedNat%[
      0xbedebcf6beeeb6fe3cbebaecbede2efeba7eb6da,
      0xbebe9efcb6feaeb6be7cbefaacfe9e6ebefa3ef69afebedebcf6beeeb6fe3cbe,
      0xbaecbede2efeba7eb6dabebe9efcb6feaeb6be7cbefaacfe9e6ebefa3ef69afe
    ]
/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 all mask required. -/
def splitPrime26Depth16D3D7AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeee,
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]

/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 all mask test. -/
def splitPrime26Depth16D3D7AllMaskTest (j : Fin 672) : Bool :=
  (splitPrime26Depth16D3D7AllMaskDoubled.testBit j.val ==
      splitPrime26Depth16D3D7AllMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth16D3D7AllMaskRequired.testBit (j.val % 336) ==
      splitPrime26Depth16D3D7AllMaskGuard (j.val % 336))

theorem splitPrime26Depth16D3D7AllMaskGuard_of_squarefree (r : Fin 336)
    (hs : Squarefree (Nat.gcd r.val 336)) :
    splitPrime26Depth16D3D7AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime26Depth16D3D7AllMaskPeriod (x y : ℤ) (h : x % 336 = y % 336) :
    splitPrime26Depth16D3D7AllMaskGood x = splitPrime26Depth16D3D7AllMaskGood y :=
  splitPrime26Depth16D3D7.intGood_congr x y h

end Freely290
