/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrime28Depth64D5D9
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 64 d5 d9 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 64 d 5 d 9 all mask good. -/
def splitPrime28Depth64D5D9AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth64D5D9.intGood z
/-- The packed integer data used for split prime 28 depth 64 d 5 d 9 all mask guard. -/
def splitPrime28Depth64D5D9AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0 ∧ r % 9 ≠ 0)
/-- The packed integer data used for split prime 28 depth 64 d 5 d 9 all mask doubled. -/
def splitPrime28Depth64D5D9AllMaskDoubled : ℕ :=
  freelyPackedNat%[
      0x6bfed2fcb9fb5bf6b3edeadafbb5bb6e,
      0x7ad7f8acfb7bf2bee96fdadeb1ff6b7edafdaafa5bf6f3ec7bdadab6bb6bfad6,
      0xf9bdfa5ef2b7e9eedaffb0be6b7ed3fca9fb7af6bbed6bdadbb5fa6a7adef9ae,
      0xfb5bf2f6e97fdadeb3bf6afed2fdb9fa5bf6b2ecebdafbb4bb6f7ad6f9adfb7a,
      0xf2bfe86edbdfb1fe6b7edafcabfb5bf6f3ed7adadbb7bb6afad6f8bcfb5ff2b6,
      0xe9efdafeb1bf6b7ed3fda8fa7bf6bbec6bdbdab4fb6b7adef9affa5af2f7e97e,
      0xdadfb2be6bfed2fcb9fb5af6b3edebdafbb5ba6e7ad7f9acfb7bf2bee96fdbde,
      0xb1ff6a7edafdabfa5bf6f2ec7bdadbb6bb6bfad6f9bdfb5ef2b7e8eedaffb1be,
      0x6b7ed2fca9fb7bf6bbed6adadbb5fb6a7adef8aefb5bf2f6e97fdadeb3bf6bfe,
      0xd2fdb8fa5bf6b3ecebdafab4bb6f7ad6f9adfa7af2bfe96edbdfb0fe6b7edafc,
      0xabfb5af6f3ed7bdadbb7ba6afad6f9bcfb5ff2b6e9efdafeb1bf6a7ed3fda9fa,
      0x7bf6baec6bdbdbb4fb6b7adef9affb5af2f7e87edadfb3be6bfed2fcb9fb5bf6,
      0xb3edeadafbb5bb6e7ad7f8acfb7bf2bee96fdadeb1ff6b7edafdaafa5bf6f3ec,
      0x7bdadab6bb6bfad6f9bdfa5ef2b7e9eedaffb0be6b7ed3fca9fb7af6bbed6bda,
      0xdbb5fa6a7adef9aefb5bf2f6e97fdadeb3bf6afed2fdb9fa5bf6b2ecebdafbb4,
      0xbb6f7ad6f9adfb7af2bfe86edbdfb1fe6b7edafcabfb5bf6f3ed7adadbb7bb6a,
      0xfad6f8bcfb5ff2b6e9efdafeb1bf6b7ed3fda8fa7bf6bbec6bdbdab4fb6b7ade,
      0xf9affa5af2f7e97edadfb2be6bfed2fcb9fb5af6b3edebdafbb5ba6e7ad7f9ac,
      0xfb7bf2bee96fdbdeb1ff6a7edafdabfa5bf6f2ec7bdadbb6bb6bfad6f9bdfb5e,
      0xf2b7e8eedaffb1be6b7ed2fca9fb7bf6bbed6adadbb5fb6a7adef8aefb5bf2f6,
      0xe97fdadeb3bf6bfed2fdb8fa5bf6b3ecebdafab4bb6f7ad6f9adfa7af2bfe96e,
      0xdbdfb0fe6b7edafcabfb5af6f3ed7bdadbb7ba6afad6f9bcfb5ff2b6e9efdafe,
      0xb1bf6a7ed3fda9fa7bf6baec6bdbdbb4fb6b7adef9affb5af2f7e87edadfb3be
    ]
/-- The packed integer data used for split prime 28 depth 64 d 5 d 9 all mask required. -/
def splitPrime28Depth64D5D9AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xee6eaeceeee6eaec,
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

/-- The packed integer data used for split prime 28 depth 64 d 5 d 9 all mask test. -/
def splitPrime28Depth64D5D9AllMaskTest (j : Fin 5760) : Bool :=
  (splitPrime28Depth64D5D9AllMaskDoubled.testBit j.val ==
      splitPrime28Depth64D5D9AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth64D5D9AllMaskRequired.testBit (j.val % 2880) ==
      splitPrime28Depth64D5D9AllMaskGuard (j.val % 2880))

theorem splitPrime28Depth64D5D9AllMaskGuard_of_squarefree (r : Fin 2880)
    (hs : Squarefree (Nat.gcd r.val 2880)) :
    splitPrime28Depth64D5D9AllMaskGuard r.val = true :=
  decide_eq_true
    ⟨(fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide))),
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime28Depth64D5D9AllMaskPeriod (x y : ℤ) (h : x % 2880 = y % 2880) :
    splitPrime28Depth64D5D9AllMaskGood x = splitPrime28Depth64D5D9AllMaskGood y :=
  splitPrime28Depth64D5D9.intGood_congr x y h

end Freely290
