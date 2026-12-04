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

/-! # Split prime 26 depth 16 d3 d7 fourteen mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 fourteen mask good. -/
def splitPrime26Depth16D3D7FourteenMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth16D3D7.intGood z
/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 fourteen mask guard. -/
def splitPrime26Depth16D3D7FourteenMaskGuard (r : ℕ) : Bool :=
  decide (r % 16 = 14 ∧ r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 fourteen mask doubled. -/
def splitPrime26Depth16D3D7FourteenMaskDoubled : ℕ :=
  freelyPackedNat%[
      0xbedebcf6beeeb6fe3cbebaecbede2efeba7eb6da,
      0xbebe9efcb6feaeb6be7cbefaacfe9e6ebefa3ef69afebedebcf6beeeb6fe3cbe,
      0xbaecbede2efeba7eb6dabebe9efcb6feaeb6be7cbefaacfe9e6ebefa3ef69afe
    ]
/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 fourteen mask required. -/
def splitPrime26Depth16D3D7FourteenMaskRequired : ℕ :=
  freelyPackedNat%[
      0x40004000400040004000,
      0x4000400040004000400040004000400040004000400040004000400040004000
    ]

/-- The packed integer data used for split prime 26 depth 16 d 3 d 7 fourteen mask test. -/
def splitPrime26Depth16D3D7FourteenMaskTest (j : Fin 672) : Bool :=
  (splitPrime26Depth16D3D7FourteenMaskDoubled.testBit j.val ==
      splitPrime26Depth16D3D7FourteenMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth16D3D7FourteenMaskRequired.testBit (j.val % 336) ==
      splitPrime26Depth16D3D7FourteenMaskGuard (j.val % 336))

theorem splitPrime26Depth16D3D7FourteenMaskGuard_of_squarefree (r : Fin 336)
    (hs : Squarefree (Nat.gcd r.val 336)) (hz : r.val % 16 = 14) :
    splitPrime26Depth16D3D7FourteenMaskGuard r.val = true :=
  decide_eq_true
    ⟨hz,
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime26Depth16D3D7FourteenMaskPeriod (x y : ℤ) (h : x % 336 = y % 336) :
    splitPrime26Depth16D3D7FourteenMaskGood x =
      splitPrime26Depth16D3D7FourteenMaskGood y :=
  splitPrime26Depth16D3D7.intGood_congr x y h

end Freely290
