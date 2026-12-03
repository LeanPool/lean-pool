/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth64D9D33
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 64 d9 d33 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 64 d 9 d 33 all mask good. -/
def splitPrime28Depth64D9D33AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth64D9D33.intGood z
/-- The packed integer data used for split prime 28 depth 64 d 9 d 33 all mask guard. -/
def splitPrime28Depth64D9D33AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0 ∧ r % 9 ≠ 0)
/-- The packed integer data used for split prime 28 depth 64 d 9 d 33 all mask doubled. -/
def splitPrime28Depth64D9D33AllMaskDoubled : ℕ :=
  freelyPackedNat%[
      0x69b6d268b0db4936db6da0da6936da4c,
      0x329b68a6db6db09a49a6da48a2d36934db6db29269b4db6830da68a69b6db2d2,
      0x69369a6c229b49b4d36db2da49a6d36ca0d368b69a6db2da49b4da6cb09a6936,
      0xd34db2da69369b4cb29348a6da69b2da6926d268b2d269b4db4d32da69a4da6c,
      0x32da48369b69a2da69b49a4ca2db49a6d36d30da69b69368b0db6834da6da29a,
      0x69b6d26c329b69269b4db0d269b6da4ca2d368a4d369b29a69b6da48b0da69b4,
      0x9a6d32d249b6db68329b48b6934da2da69b6da6c22d369b6d269b0da4936db6c,
      0xa0da6836da4d329a69a6da6cb09b49a6db49a2d26934db6cb29368b4db6930da,
      0x69a69a6cb2d269369b6d229a49b4d36cb2da48a6d36da0d269b69a6cb2db49b4,
      0xda6db09a6936d34cb2db68369b4db29249a6da68b2db6926d369b2d269b4db4c,
      0x32db68a4da6d32da49369a68a2db69b49b4da2da49a6d36c30db68b69369b0da,
      0x6934da6ca29b69b6d26d329a69269b4cb0d368b6da4da2d269a4d268b29a69b6,
      0xdb49b0da69b49a6c32d348b6db69329a49b6924ca2da69b6db6d22d269b6d268,
      0xb0db4836db6da0da6936da4c329b69a6db6db09a49a6db48a2d36834db6db292,
      0x69b4da6830da69a69b6db2d269369b6c229b48b4d36db2da49a6d26ca0d369b6,
      0x9a6db2da49b4da6cb09a6836d34db2da69369a4cb29349a6da69b2da6926d368,
      0xb2d268b4db4d32da69a4da6c32da49369b69a2da69b49b4ca2db48a6d36d30da,
      0x69b69268b0db6934da6da29a69b6d26c329b68269b4db0d269b6da4ca2d369a4,
      0xd369b29a69b6db48b0da68b49a6d32d249b6da68329b49b6934da2da69b6db6c,
      0x22d368b6d269b0da4936da6ca0da6936da4d329a69a6db6cb09b48a6db49a2d2,
      0x6934da6cb29369b4db6930da69a69b6cb2d268369b6d229a49b4d26cb2da49a6,
      0xd36da0d269b69a6cb2db48b4da6db09a6936d24cb2db69369b4db29249a6da68,
      0xb2db6826d369b2d269b4da4c32db69a4da6d32da49369b68a2db68b49b4da2da,
      0x49a6d26c30db69b69369b0da6934da6ca29b68b6d26d329a69269a4cb0d369b6,
      0xda4da2d269a4d368b29a68b6db49b0da69b49a6c32d349b6db69329a49b6934c,
      0xa2da68b6db6d22d269b6d268b0db4936db6da0da6936da4c329b68a6db6db09a,
      0x49a6da48a2d36934db6db29269b4db6830da68a69b6db2d269369a6c229b49b4,
      0xd36db2da49a6d36ca0d368b69a6db2da49b4da6cb09a6936d34db2da69369b4c,
      0xb29348a6da69b2da6926d268b2d269b4db4d32da69a4da6c32da48369b69a2da,
      0x69b49a4ca2db49a6d36d30da69b69368b0db6834da6da29a69b6d26c329b6926,
      0x9b4db0d269b6da4ca2d368a4d369b29a69b6da48b0da69b49a6d32d249b6db68,
      0x329b48b6934da2da69b6da6c22d369b6d269b0da4936db6ca0da6836da4d329a,
      0x69a6da6cb09b49a6db49a2d26934db6cb29368b4db6930da69a69a6cb2d26936,
      0x9b6d229a49b4d36cb2da48a6d36da0d269b69a6cb2db49b4da6db09a6936d34c,
      0xb2db68369b4db29249a6da68b2db6926d369b2d269b4db4c32db68a4da6d32da,
      0x49369a68a2db69b49b4da2da49a6d36c30db68b69369b0da6934da6ca29b69b6,
      0xd26d329a69269b4cb0d368b6da4da2d269a4d268b29a69b6db49b0da69b49a6c,
      0x32d348b6db69329a49b6924ca2da69b6db6d22d269b6d268b0db4836db6da0da,
      0x6936da4c329b69a6db6db09a49a6db48a2d36834db6db29269b4da6830da69a6,
      0x9b6db2d269369b6c229b48b4d36db2da49a6d26ca0d369b69a6db2da49b4da6c,
      0xb09a6836d34db2da69369a4cb29349a6da69b2da6926d368b2d268b4db4d32da,
      0x69a4da6c32da49369b69a2da69b49b4ca2db48a6d36d30da69b69268b0db6934,
      0xda6da29a69b6d26c329b68269b4db0d269b6da4ca2d369a4d369b29a69b6db48,
      0xb0da68b49a6d32d249b6da68329b49b6934da2da69b6db6c22d368b6d269b0da,
      0x4936da6ca0da6936da4d329a69a6db6cb09b48a6db49a2d26934da6cb29369b4,
      0xdb6930da69a69b6cb2d268369b6d229a49b4d26cb2da49a6d36da0d269b69a6c,
      0xb2db48b4da6db09a6936d24cb2db69369b4db29249a6da68b2db6826d369b2d2,
      0x69b4da4c32db69a4da6d32da49369b68a2db68b49b4da2da49a6d26c30db69b6,
      0x9369b0da6934da6ca29b68b6d26d329a69269a4cb0d369b6da4da2d269a4d368,
      0xb29a68b6db49b0da69b49a6c32d349b6db69329a49b6934ca2da68b6db6d22d2
    ]
/-- The packed integer data used for split prime 28 depth 64 d 9 d 33 all mask required. -/
def splitPrime28Depth64D9D33AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6,
      0xeaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6e,
      0xaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6ea,
      0xeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eae,
      0xceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee,
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceee,
      0xe6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee,
      0x6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6,
      0xeaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6e,
      0xaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6ea,
      0xeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eae,
      0xceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee,
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceee,
      0xe6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee,
      0x6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6,
      0xeaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6e,
      0xaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6ea,
      0xeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eae,
      0xceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee
    ]

/-- The packed integer data used for split prime 28 depth 64 d 9 d 33 all mask test. -/
def splitPrime28Depth64D9D33AllMaskTest (j : Fin 12672) : Bool :=
  (splitPrime28Depth64D9D33AllMaskDoubled.testBit j.val ==
      splitPrime28Depth64D9D33AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth64D9D33AllMaskRequired.testBit (j.val % 6336) ==
      splitPrime28Depth64D9D33AllMaskGuard (j.val % 6336))

theorem splitPrime28Depth64D9D33AllMaskGuard_of_squarefree (r : Fin 6336)
    (hs : Squarefree (Nat.gcd r.val 6336)) :
    splitPrime28Depth64D9D33AllMaskGuard r.val = true :=
  decide_eq_true
    ⟨(fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide))),
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime28Depth64D9D33AllMaskPeriod (x y : ℤ) (h : x % 6336 = y % 6336) :
    splitPrime28Depth64D9D33AllMaskGood x = splitPrime28Depth64D9D33AllMaskGood y :=
  splitPrime28Depth64D9D33.intGood_congr x y h

end Freely290
