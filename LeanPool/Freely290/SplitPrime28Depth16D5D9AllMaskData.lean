/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth16D5D9
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 16 d5 d9 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 16 d 5 d 9 all mask good. -/
def splitPrime28Depth16D5D9AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth16D5D9.intGood z
/-- The packed integer data used for split prime 28 depth 16 d 5 d 9 all mask guard. -/
def splitPrime28Depth16D5D9AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0 ∧ r % 9 ≠ 0)
/-- The packed integer data used for split prime 28 depth 16 d 5 d 9 all mask doubled. -/
def splitPrime28Depth16D5D9AllMaskDoubled : ℕ :=
  freelyPackedNat%[
      0x6afed2fcb8fa5af6b2eceadafab4ba6e7ad6f8ac,
      0xfa7af2bee86edadeb0fe6a7edafcaafa5af6f2ec7adadab6ba6afad6f8bcfa5e,
      0xf2b6e8eedafeb0be6a7ed2fca8fa7af6baec6adadab4fa6a7adef8aefa5af2f6,
      0xe87edadeb2be6afed2fcb8fa5af6b2eceadafab4ba6e7ad6f8acfa7af2bee86e,
      0xdadeb0fe6a7edafcaafa5af6f2ec7adadab6ba6afad6f8bcfa5ef2b6e8eedafe,
      0xb0be6a7ed2fca8fa7af6baec6adadab4fa6a7adef8aefa5af2f6e87edadeb2be
    ]
/-- The packed integer data used for split prime 28 depth 16 d 5 d 9 all mask required. -/
def splitPrime28Depth16D5D9AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee
    ]

/-- The packed integer data used for split prime 28 depth 16 d 5 d 9 all mask test. -/
def splitPrime28Depth16D5D9AllMaskTest (j : Fin 1440) : Bool :=
  (splitPrime28Depth16D5D9AllMaskDoubled.testBit j.val ==
      splitPrime28Depth16D5D9AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth16D5D9AllMaskRequired.testBit (j.val % 720) ==
      splitPrime28Depth16D5D9AllMaskGuard (j.val % 720))

theorem splitPrime28Depth16D5D9AllMaskGuard_of_squarefree (r : Fin 720)
    (hs : Squarefree (Nat.gcd r.val 720)) :
    splitPrime28Depth16D5D9AllMaskGuard r.val = true :=
  decide_eq_true
    ⟨(fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide))),
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime28Depth16D5D9AllMaskPeriod (x y : ℤ) (h : x % 720 = y % 720) :
    splitPrime28Depth16D5D9AllMaskGood x = splitPrime28Depth16D5D9AllMaskGood y :=
  splitPrime28Depth16D5D9.intGood_congr x y h

end Freely290
