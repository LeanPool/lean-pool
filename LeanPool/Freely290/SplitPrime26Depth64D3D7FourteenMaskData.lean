/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime26Depth64D3D7
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 26 depth 64 d3 d7 fourteen mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 64 d 3 d 7 fourteen mask good. -/
def splitPrime26Depth64D3D7FourteenMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth64D3D7.intGood z
/-- The packed integer data used for split prime 26 depth 64 d 3 d 7 fourteen mask guard. -/
def splitPrime26Depth64D3D7FourteenMaskGuard (r : ℕ) : Bool :=
  decide (r % 16 = 14 ∧ r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 64 d 3 d 7 fourteen mask doubled. -/
def splitPrime26Depth64D3D7FourteenMaskDoubled : ℕ :=
  freelyPackedNat%[
      0xbedfbdf6bfefb7fe3cbfbbecbfdf2ffe,
      0xba7fb7dabfbe9ffcb6ffafb6bf7dbffaacff9f6ebefb3ff69affbedebdf6bfee,
      0xb6ff3dbebbedbfde2efebb7eb7dbbfbe9efdb6feafb7bf7cbefbadfe9f6fbefa,
      0x3ef79bfebedfbdf6beefb7fe3dbfbbecbedf2ffebb7fb7dabebe9ffcb6ffafb6,
      0xbe7dbffaadff9f6ebefb3ff69bffbedebcf6bfeeb7ff3dbebaedbfde2ffebb7e,
      0xb6dbbfbe9ffdb6feaeb7bf7cbffbadfe9e6fbefa3ff79bfebedfbdf6bfefb7fe,
      0x3cbfbbecbfdf2ffeba7fb7dabfbe9ffcb6ffafb6bf7dbffaacff9f6ebefb3ff6,
      0x9affbedebdf6bfeeb6ff3dbebbedbfde2efebb7eb7dbbfbe9efdb6feafb7bf7c,
      0xbefbadfe9f6fbefa3ef79bfebedfbdf6beefb7fe3dbfbbecbedf2ffebb7fb7da,
      0xbebe9ffcb6ffafb6be7dbffaadff9f6ebefb3ff69bffbedebcf6bfeeb7ff3dbe,
      0xbaedbfde2ffebb7eb6dbbfbe9ffdb6feaeb7bf7cbffbadfe9e6fbefa3ff79bfe
    ]
/-- The packed integer data used for split prime 26 depth 64 d 3 d 7 fourteen mask required. -/
def splitPrime26Depth64D3D7FourteenMaskRequired : ℕ :=
  freelyPackedNat%[
      0x4000400040004000,
      5 × 0x4000400040004000400040004000400040004000400040004000400040004000
    ]

/-- The packed integer data used for split prime 26 depth 64 d 3 d 7 fourteen mask test. -/
def splitPrime26Depth64D3D7FourteenMaskTest (j : Fin 2688) : Bool :=
  (splitPrime26Depth64D3D7FourteenMaskDoubled.testBit j.val ==
      splitPrime26Depth64D3D7FourteenMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth64D3D7FourteenMaskRequired.testBit (j.val % 1344) ==
      splitPrime26Depth64D3D7FourteenMaskGuard (j.val % 1344))

theorem splitPrime26Depth64D3D7FourteenMaskGuard_of_squarefree (r : Fin 1344)
    (hs : Squarefree (Nat.gcd r.val 1344)) (hz : r.val % 16 = 14) :
    splitPrime26Depth64D3D7FourteenMaskGuard r.val = true :=
  decide_eq_true
    ⟨hz,
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime26Depth64D3D7FourteenMaskPeriod (x y : ℤ) (h : x % 1344 = y % 1344) :
    splitPrime26Depth64D3D7FourteenMaskGood x =
      splitPrime26Depth64D3D7FourteenMaskGood y :=
  splitPrime26Depth64D3D7.intGood_congr x y h

end Freely290
