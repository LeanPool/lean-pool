/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth16D5D33
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 16 d5 d33 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 16 d 5 d 33 all mask good. -/
def splitPrime28Depth16D5D33AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth16D5D33.intGood z
/-- The packed integer data used for split prime 28 depth 16 d 5 d 33 all mask guard. -/
def splitPrime28Depth16D5D33AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for split prime 28 depth 16 d 5 d 33 all mask doubled. -/
def splitPrime28Depth16D5D33AllMaskDoubled : ℕ :=
  freelyPackedNat%[
      0x6afed2fcb8fa5af6faeceadafab6fa6e7adef8ae,
      0xfa5ef2b6e8eedadeb2fe6a7ed2fcbafa7af6faec7adafab4ba6e7ad6f8befa7a,
      0xf2bee8fedadeb2fe6afed2fca8fa7af6b2ecfadadab4fa6efadef8befa5ef2be,
      0xe86edadeb0be6afedafcaafa7af6f2ecfadafab4fa6a7adef8acfa7ef2f6e87e,
      0xdafeb2be6afed2fcaafa5af6f2ec6adafab6ba6afadef8bcfa7ef2bee87edade,
      0xb2be6a7edafcb8fa5af6faeceadafab4fa6afad6f8bcfa5af2fee8eedafeb2fe,
      0x6a7edafcaafa5af6b2eceadadab6fa6e7ad6f8befa7af2fee87edafeb0be6a7e,
      0xd2fcbafa7af6baecfadadab6fa6afad6f8acfa7af2b6e8fedadeb0fe6afedafc,
      0xbafa5af6baec6adadab4ba6efadef8aefa7ef2f6e8fedafeb0fe6a7edafca8fa,
      0x7af6f2ec7adafab6ba6efad6f8aefa5af2f6e86edafeb2be6afedafcb8fa7af6,
      0xbaec7adadab6ba6a7adef8bcfa5ef2fee8eedafeb0fe6afed2fcb8fa5af6faec,
      0xeadafab6fa6e7adef8aefa5ef2b6e8eedadeb2fe6a7ed2fcbafa7af6faec7ada,
      0xfab4ba6e7ad6f8befa7af2bee8fedadeb2fe6afed2fca8fa7af6b2ecfadadab4,
      0xfa6efadef8befa5ef2bee86edadeb0be6afedafcaafa7af6f2ecfadafab4fa6a,
      0x7adef8acfa7ef2f6e87edafeb2be6afed2fcaafa5af6f2ec6adafab6ba6afade,
      0xf8bcfa7ef2bee87edadeb2be6a7edafcb8fa5af6faeceadafab4fa6afad6f8bc,
      0xfa5af2fee8eedafeb2fe6a7edafcaafa5af6b2eceadadab6fa6e7ad6f8befa7a,
      0xf2fee87edafeb0be6a7ed2fcbafa7af6baecfadadab6fa6afad6f8acfa7af2b6,
      0xe8fedadeb0fe6afedafcbafa5af6baec6adadab4ba6efadef8aefa7ef2f6e8fe,
      0xdafeb0fe6a7edafca8fa7af6f2ec7adafab6ba6efad6f8aefa5af2f6e86edafe,
      0xb2be6afedafcb8fa7af6baec7adadab6ba6a7adef8bcfa5ef2fee8eedafeb0fe
    ]
/-- The packed integer data used for split prime 28 depth 16 d 5 d 33 all mask required. -/
def splitPrime28Depth16D5D33AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeee,
      10 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]

/-- The packed integer data used for split prime 28 depth 16 d 5 d 33 all mask test. -/
def splitPrime28Depth16D5D33AllMaskTest (j : Fin 5280) : Bool :=
  (splitPrime28Depth16D5D33AllMaskDoubled.testBit j.val ==
      splitPrime28Depth16D5D33AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth16D5D33AllMaskRequired.testBit (j.val % 2640) ==
      splitPrime28Depth16D5D33AllMaskGuard (j.val % 2640))

theorem splitPrime28Depth16D5D33AllMaskGuard_of_squarefree (r : Fin 2640)
    (hs : Squarefree (Nat.gcd r.val 2640)) :
    splitPrime28Depth16D5D33AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime28Depth16D5D33AllMaskPeriod (x y : ℤ) (h : x % 2640 = y % 2640) :
    splitPrime28Depth16D5D33AllMaskGood x = splitPrime28Depth16D5D33AllMaskGood y :=
  splitPrime28Depth16D5D33.intGood_congr x y h

end Freely290
