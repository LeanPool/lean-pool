/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime28Depth64D5D33
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 64 d5 d33 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 64 d 5 d 33 all mask good. -/
def splitPrime28Depth64D5D33AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth64D5D33.intGood z
/-- The packed integer data used for split prime 28 depth 64 d 5 d 33 all mask guard. -/
def splitPrime28Depth64D5D33AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for split prime 28 depth 64 d 5 d 33 all mask doubled. -/
def splitPrime28Depth64D5D33AllMaskDoubled : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6bfed2fcb9fb5bf6fbed,
            0xeadafbb7fb6e7adff8aefb5ff2b6e9efdadeb3ff6b7ed3fdbafa7bf6fbec7bda,
            0xfab4bb6f7ad6f9bffa7af2bfe9fedbdfb2fe6bfed3fca9fb7af6b3edfbdadbb5,
            0xfa6efadef9befb5ff2bee96fdbdeb1bf6afedafdabfa7bf6f2ecfbdafbb4fb6b,
            0x7adef9adfb7ef2f7e87edbffb3be6bfed2fcabfb5bf6f3ed6adafbb7bb6afadf,
            0xf8bcfb7ff2bee97fdadeb3bf6b7edbfdb8fa5bf6fbecebdbfab4fb6bfad6f9bd,
            0xfa5af2ffe9eedaffb2fe6b7edbfcabfb5af6b3edebdadbb7fa6e7ad7f9befb7b,
            0xf2fee97fdafeb1bf6a7ed2fdbbfa7bf6baecfbdbdbb6fb6bfad6f9adfb7af2b7,
            0xe8fedbdfb1fe6bfedafcbbfb5bf6bbed6adadbb5bb6efadef8aefb7ff2f6e9ff,
            0xdafeb1ff6b7edafda8fa7bf6f3ec7bdbfab6bb6ffad6f9affa5af2f7e96edbff,
            0xb2be6bfedbfcb9fb7af6bbed7bdadbb7ba6a7adff9bcfb5ff2fee9efdbfeb1ff
          ]
        freelyPackedNat%[
            0x6afed2fdb9fa5bf6faec,
            0xebdafbb6fb6f7adef9affb5ef2b7e8eedadfb3fe6b7ed2fcbbfb7bf6fbed7ada,
            0xfbb5bb6e7ad6f8befb7bf2bee9ffdadeb3ff6bfed3fda8fa7bf6b3ecfbdbdab4,
            0xfb6ffadef9bffa5ef2bfe96edbdfb0be6bfedafcabfb7af6f3edfbdafbb5fa6a,
            0x7adef9acfb7ff2f6e97fdbfeb3bf6afed3fdabfa5bf6f2ec6bdbfbb6bb6bfade,
            0xf9bdfb7ef2bfe87edadfb3be6b7edafcb9fb5bf6fbedeadafbb5fb6afad6f8bc,
            0xfb5bf2fee9efdafeb3ff6b7edbfdaafa5bf6b3ecebdadab6fb6f7ad6f9bffa7a,
            0xf2ffe97edaffb0be6b7ed2fcbbfb7af6bbedfbdadbb7fa6afad7f9acfb7bf2b6,
            0xe9ffdbdeb1ff6afedafdbbfa5bf6baec6bdbdbb4bb6ffadef9affb7ef2f7e8fe,
            0xdaffb1fe6b7edafca9fb7bf6f3ed7adafbb7bb6efad7f8aefb5bf2f6e96fdafe,
            0xb3bf6bfedbfdb8fa7bf6bbec7bdadab6bb6b7adef9bdfa5ef2ffe9eedbffb0fe
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6bfed2fcb9fb5af6fbed,
            0xebdafbb7fa6e7adff9aefb5ff2b6e9efdadeb3ff6a7ed3fdbbfa7bf6faec7bda,
            0xfbb4bb6f7ad6f9bffb7af2bfe8fedbdfb3fe6bfed2fca9fb7bf6b3edfadadbb5,
            0xfb6efadef8befb5ff2bee96fdadeb1bf6bfedafdaafa7bf6f3ecfbdafab4fb6b,
            0x7adef9adfa7ef2f7e97edbffb2be6bfed3fcabfb5af6f3ed6bdafbb7ba6afadf,
            0xf9bcfb7ff2bee97fdadeb3bf6a7edbfdb9fa5bf6faecebdbfbb4fb6bfad6f9bd,
            0xfb5af2ffe8eedaffb3fe6b7edafcabfb5bf6b3edeadadbb7fb6e7ad7f8befb7b,
            0xf2fee97fdafeb1bf6b7ed2fdbafa7bf6bbecfbdbdab6fb6bfad6f9adfa7af2b7,
            0xe9fedbdfb0fe6bfedafcbbfb5af6bbed6bdadbb5ba6efadef9aefb7ff2f6e9ff,
            0xdafeb1ff6a7edafda9fa7bf6f2ec7bdbfbb6bb6ffad6f9affb5af2f7e86edbff,
            0xb3be6bfedafcb9fb7bf6bbed7adadbb7bb6a7adff8bcfb5ff2fee9efdafeb1ff
          ]
        freelyPackedNat%[
            0x6bfed2fdb8fa5bf6fbec,
            0xebdafab6fb6f7adef9affa5ef2b7e9eedadfb2fe6b7ed3fcbbfb7af6fbed7bda,
            0xfbb5ba6e7ad6f9befb7bf2bee9ffdbdeb3ff6afed3fda9fa7bf6b2ecfbdbdbb4,
            0xfb6ffadef9bffb5ef2bfe86edbdfb1be6bfedafcabfb7bf6f3edfadafbb5fb6a,
            0x7adef8acfb7ff2f6e97fdafeb3bf6bfed3fdaafa5bf6f3ec6bdbfab6bb6bfade,
            0xf9bdfa7ef2bfe97edadfb2be6b7edbfcb9fb5af6fbedebdafbb5fa6afad6f9bc,
            0xfb5bf2fee9efdafeb3ff6a7edbfdabfa5bf6b2ecebdadbb6fb6f7ad6f9bffb7a,
            0xf2ffe87edaffb1be6b7ed2fcbbfb7bf6bbedfadadbb7fb6afad7f8acfb7bf2b6,
            0xe9ffdadeb1ff6bfedafdbafa5bf6bbec6bdbdab4bb6ffadef9affa7ef2f7e9fe,
            0xdaffb0fe6b7edafca9fb7af6f3ed7bdafbb7ba6efad7f9aefb5bf2f6e96fdbfe,
            0xb3bf6afedbfdb9fa7bf6baec7bdadbb6bb6b7adef9bdfb5ef2ffe8eedbffb1fe
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6bfed2fcb9fb5bf6fbed,
            0xeadafbb7fb6e7adff8aefb5ff2b6e9efdadeb3ff6b7ed3fdbafa7bf6fbec7bda,
            0xfab4bb6f7ad6f9bffa7af2bfe9fedbdfb2fe6bfed3fca9fb7af6b3edfbdadbb5,
            0xfa6efadef9befb5ff2bee96fdbdeb1bf6afedafdabfa7bf6f2ecfbdafbb4fb6b,
            0x7adef9adfb7ef2f7e87edbffb3be6bfed2fcabfb5bf6f3ed6adafbb7bb6afadf,
            0xf8bcfb7ff2bee97fdadeb3bf6b7edbfdb8fa5bf6fbecebdbfab4fb6bfad6f9bd,
            0xfa5af2ffe9eedaffb2fe6b7edbfcabfb5af6b3edebdadbb7fa6e7ad7f9befb7b,
            0xf2fee97fdafeb1bf6a7ed2fdbbfa7bf6baecfbdbdbb6fb6bfad6f9adfb7af2b7,
            0xe8fedbdfb1fe6bfedafcbbfb5bf6bbed6adadbb5bb6efadef8aefb7ff2f6e9ff,
            0xdafeb1ff6b7edafda8fa7bf6f3ec7bdbfab6bb6ffad6f9affa5af2f7e96edbff,
            0xb2be6bfedbfcb9fb7af6bbed7bdadbb7ba6a7adff9bcfb5ff2fee9efdbfeb1ff
          ]
        freelyPackedNat%[
            0x6afed2fdb9fa5bf6faec,
            0xebdafbb6fb6f7adef9affb5ef2b7e8eedadfb3fe6b7ed2fcbbfb7bf6fbed7ada,
            0xfbb5bb6e7ad6f8befb7bf2bee9ffdadeb3ff6bfed3fda8fa7bf6b3ecfbdbdab4,
            0xfb6ffadef9bffa5ef2bfe96edbdfb0be6bfedafcabfb7af6f3edfbdafbb5fa6a,
            0x7adef9acfb7ff2f6e97fdbfeb3bf6afed3fdabfa5bf6f2ec6bdbfbb6bb6bfade,
            0xf9bdfb7ef2bfe87edadfb3be6b7edafcb9fb5bf6fbedeadafbb5fb6afad6f8bc,
            0xfb5bf2fee9efdafeb3ff6b7edbfdaafa5bf6b3ecebdadab6fb6f7ad6f9bffa7a,
            0xf2ffe97edaffb0be6b7ed2fcbbfb7af6bbedfbdadbb7fa6afad7f9acfb7bf2b6,
            0xe9ffdbdeb1ff6afedafdbbfa5bf6baec6bdbdbb4bb6ffadef9affb7ef2f7e8fe,
            0xdaffb1fe6b7edafca9fb7bf6f3ed7adafbb7bb6efad7f8aefb5bf2f6e96fdafe,
            0xb3bf6bfedbfdb8fa7bf6bbec7bdadab6bb6b7adef9bdfa5ef2ffe9eedbffb0fe
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0x6bfed2fcb9fb5af6fbed,
            0xebdafbb7fa6e7adff9aefb5ff2b6e9efdadeb3ff6a7ed3fdbbfa7bf6faec7bda,
            0xfbb4bb6f7ad6f9bffb7af2bfe8fedbdfb3fe6bfed2fca9fb7bf6b3edfadadbb5,
            0xfb6efadef8befb5ff2bee96fdadeb1bf6bfedafdaafa7bf6f3ecfbdafab4fb6b,
            0x7adef9adfa7ef2f7e97edbffb2be6bfed3fcabfb5af6f3ed6bdafbb7ba6afadf,
            0xf9bcfb7ff2bee97fdadeb3bf6a7edbfdb9fa5bf6faecebdbfbb4fb6bfad6f9bd,
            0xfb5af2ffe8eedaffb3fe6b7edafcabfb5bf6b3edeadadbb7fb6e7ad7f8befb7b,
            0xf2fee97fdafeb1bf6b7ed2fdbafa7bf6bbecfbdbdab6fb6bfad6f9adfa7af2b7,
            0xe9fedbdfb0fe6bfedafcbbfb5af6bbed6bdadbb5ba6efadef9aefb7ff2f6e9ff,
            0xdafeb1ff6a7edafda9fa7bf6f2ec7bdbfbb6bb6ffad6f9affb5af2f7e86edbff,
            0xb3be6bfedafcb9fb7bf6bbed7adadbb7bb6a7adff8bcfb5ff2fee9efdafeb1ff
          ]
        freelyPackedNat%[
            0x6bfed2fdb8fa5bf6fbec,
            0xebdafab6fb6f7adef9affa5ef2b7e9eedadfb2fe6b7ed3fcbbfb7af6fbed7bda,
            0xfbb5ba6e7ad6f9befb7bf2bee9ffdbdeb3ff6afed3fda9fa7bf6b2ecfbdbdbb4,
            0xfb6ffadef9bffb5ef2bfe86edbdfb1be6bfedafcabfb7bf6f3edfadafbb5fb6a,
            0x7adef8acfb7ff2f6e97fdafeb3bf6bfed3fdaafa5bf6f3ec6bdbfab6bb6bfade,
            0xf9bdfa7ef2bfe97edadfb2be6b7edbfcb9fb5af6fbedebdafbb5fa6afad6f9bc,
            0xfb5bf2fee9efdafeb3ff6a7edbfdabfa5bf6b2ecebdadbb6fb6f7ad6f9bffb7a,
            0xf2ffe87edaffb1be6b7ed2fcbbfb7bf6bbedfadadbb7fb6afad7f8acfb7bf2b6,
            0xe9ffdadeb1ff6bfedafdbafa5bf6bbec6bdbdab4bb6ffadef9affa7ef2f7e9fe,
            0xdaffb0fe6b7edafca9fb7af6f3ed7bdafbb7ba6efad7f9aefb5bf2f6e96fdbfe,
            0xb3bf6afedbfdb9fa7bf6baec7bdadbb6bb6b7adef9bdfb5ef2ffe8eedbffb1fe
          ])))
/-- The packed integer data used for split prime 28 depth 64 d 5 d 33 all mask required. -/
def splitPrime28Depth64D5D33AllMaskRequired : ℕ :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeee,
      41 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]

/-- The packed integer data used for split prime 28 depth 64 d 5 d 33 all mask test. -/
def splitPrime28Depth64D5D33AllMaskTest (j : Fin 21120) : Bool :=
  (splitPrime28Depth64D5D33AllMaskDoubled.testBit j.val ==
      splitPrime28Depth64D5D33AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth64D5D33AllMaskRequired.testBit (j.val % 10560) ==
      splitPrime28Depth64D5D33AllMaskGuard (j.val % 10560))

theorem splitPrime28Depth64D5D33AllMaskGuard_of_squarefree (r : Fin 10560)
    (hs : Squarefree (Nat.gcd r.val 10560)) :
    splitPrime28Depth64D5D33AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime28Depth64D5D33AllMaskPeriod (x y : ℤ) (h : x % 10560 = y % 10560) :
    splitPrime28Depth64D5D33AllMaskGood x = splitPrime28Depth64D5D33AllMaskGood y :=
  splitPrime28Depth64D5D33.intGood_congr x y h

end Freely290
