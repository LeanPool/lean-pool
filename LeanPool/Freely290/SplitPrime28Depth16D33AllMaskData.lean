/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth16D33
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 16 d33 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 16 d 33 all mask good. -/
def splitPrime28Depth16D33AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth16D33.intGood z
/-- The packed integer data used for split prime 28 depth 16 d 33 all mask guard. -/
def splitPrime28Depth16D33AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for split prime 28 depth 16 d 33 all mask doubled. -/
def splitPrime28Depth16D33AllMaskDoubled : ℕ :=
  freelyPackedNat%[
      0x68b69268,
      0xb0da4834da6ca09a6836d24c329a68269a4cb09248a6da48a2d26824d268b292,
      0x68b4da4830da68a49a6c32d248369a68229a48b4924ca2da48a6d26c20d268b6,
      0x9268b0da4834da6ca09a6836d24c329a68269a4cb09248a6da48a2d26824d268,
      0xb29268b4da4830da68a49a6c32d248369a68229a48b4924ca2da48a6d26c20d2
    ]
/-- The packed integer data used for split prime 28 depth 16 d 33 all mask required. -/
def splitPrime28Depth16D33AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xeeee,
      2 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]

/-- The packed integer data used for split prime 28 depth 16 d 33 all mask test. -/
def splitPrime28Depth16D33AllMaskTest (j : Fin 1056) : Bool :=
  (splitPrime28Depth16D33AllMaskDoubled.testBit j.val ==
      splitPrime28Depth16D33AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth16D33AllMaskRequired.testBit (j.val % 528) ==
      splitPrime28Depth16D33AllMaskGuard (j.val % 528))

theorem splitPrime28Depth16D33AllMaskGuard_of_squarefree (r : Fin 528)
    (hs : Squarefree (Nat.gcd r.val 528)) :
    splitPrime28Depth16D33AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime28Depth16D33AllMaskPeriod (x y : ℤ) (h : x % 528 = y % 528) :
    splitPrime28Depth16D33AllMaskGood x = splitPrime28Depth16D33AllMaskGood y :=
  splitPrime28Depth16D33.intGood_congr x y h

end Freely290
