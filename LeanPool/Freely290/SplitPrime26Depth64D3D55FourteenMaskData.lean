/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime26Depth64D3D55
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 26 depth 64 d3 d55 fourteen mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 64 d 3 d 55 fourteen mask good. -/
def splitPrime26Depth64D3D55FourteenMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth64D3D55.intGood z
/-- The packed integer data used for split prime 26 depth 64 d 3 d 55 fourteen mask guard. -/
def splitPrime26Depth64D3D55FourteenMaskGuard (r : ℕ) : Bool :=
  decide (r % 16 = 14 ∧ r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 64 d 3 d 55 fourteen mask doubled. -/
def splitPrime26Depth64D3D55FourteenMaskDoubled : ℕ :=
  (packedWordAppend 10560
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6ff2df69b7db7fa2eb6,
            0x9fecb7db2fb69a6db6da2db7bb6eb6dbadbe9b7db6fe2cbe9b7cb6db2fb69a6d,
            0xbfda3db69f6cbedbadb6bb6db6daacb69b7cb6db2dfe9aedb6fa2ff69f6cbedb,
            0x2fb69f6db6daacb69b6eb6df2db69a7fb6fa2dfe9b7cb6fb2db69f6db6da3eb6,
            0xbb6cbedbbdb69a6fb6daadb79b6cb6fb2db69bfdb7da2cf69fecbedb3fb69e6d,
            0xbeda2db79b6cb6dfadbe9b6fb6fe2cf69bfcb6fb2df69a6dbeda2db6bf6cb6db,
            0x3db6bb6fb6deacb79b6eb6db2df69a6db7fa2fb69becbedb3db6bf6dbeda3cb6,
            0x9b6eb6db2dbe9a7db6de2dfe9becb6fb2df69bedb6da3cb69b6cbedbadb6ba6f,
            0xb6de2dbf9b6eb6df2db69bedb6da2ef69f6cb7db3fb6ba6dbeda3db6bb6cb6df,
            0x2db69b7fb6fa2cbe9bfcb7db2ff69aedb7da2db6bb6cb6dbbdb69b6db6deacbe,
            0x9b7eb6df2dbe9a6db7da2db69fecbedb2fb6bf6db6dabcb6bb6cb6db2dbe9a6d
          ]
        freelyPackedNat%[
            0xb6fe2df69b7cb6fb2fb6,
            0x9fedb7da2eb69b6cb6db2db6ba6fb6daadbf9b7cb6ff2dbe9b7db6da2eb69b6c,
            0xbfdb3db69e6dbedaadb7bb6cb6dbadb69b7db6da2cfe9becb6fb2ff69e6dbfda,
            0x2fb69f6cb6dbadb69b6fb6de2cb79b7eb6fb2dfe9a7db6fa2db69f6cb6db3fb6,
            0xbb6dbedabcb79b6eb6dbadb69a6db6fa2db69bfcb6db2df69fedbeda3eb69f6c,
            0xbedb2db69a6db6deadbe9b6eb6ff2df69bfdb6fa2cf69b6cbedb2db6be6db6da,
            0x3db7bb6eb6dfadb69b6fb6da2cf69b6cb7fb2fb69aedbfda3db6bf6cbedb3db6,
            0x9b6fb6da2cbf9b7cb6df2dfe9aedb7fa2df69becb6db3db69b6dbedaacb6bb6e,
            0xb6df2dbe9a6fb6de2db69becb6db2ff69f6db7da3eb6bb6cbedb3db6ba6db6de,
            0x2db69b7eb6fb2dbe9bfdb7da2ef69becb7db2db6ba6db6dabdb79b6cb6dfadbe,
            0x9b7fb6de2cbe9b6cb7db2db69eedbeda2fb6bf6cb6dbbdb6bb6db6da2cbe9b6c
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6ff2df69a7db7fa2fb6,
            0x9fecb6db2fb69b6db6da2cb7bb6eb6dbadbe9a7db6fe2dbe9b7cb6db2fb69b6d,
            0xbfda3cb69f6cbedbadb6ba6db6daadb69b7cb6db2dfe9bedb6fa2ef69f6cbfdb,
            0x2fb69e6db6daadb69b6eb6df2db69b7fb6fa2cfe9b7cb6fb2db69e6db6da3fb6,
            0xbb6cbedbbdb69b6fb6daacb79b6cb6fb2db69afdb7da2df69fecbedb3fb69f6d,
            0xbeda2cb79b6cb6dfadbe9a6fb6fe2df69bfcb6fb2df69b6dbeda2cb6bf6cb6db,
            0x3db6ba6fb6deadb79b6eb6db2df69b6db7fa2eb69becbfdb3db6be6dbeda3db6,
            0x9b6eb6db2dbe9b7db6de2cfe9becb7fb2df69aedb6da3db69b6cbedbadb6bb6f,
            0xb6de2cbf9b6eb6df2db69aedb6da2ff69f6cb6db3fb6bb6dbeda3cb6bb6cb6df,
            0x2db69a7fb6fa2dbe9bfcb6db2ff69bedb7da2cb6bb6cb6dbbdb69a6db6deadbe,
            0x9b7eb6df2dbe9b6db7da2cb69fecbedb2fb6be6db6dabdb6bb6cb6db2dbe9b6d
          ]
        freelyPackedNat%[
            0xb6fe2cf69b7cb7fb2fb6,
            0x9eedb7da2fb69b6cb6db2db6bb6fb6daacbf9b7cb6ff2dbe9a7db6da2fb69b6c,
            0xbedb3db69f6dbedaacb7bb6cb6dbadb69a7db6da2dfe9becb6fb2ff69f6dbfda,
            0x2eb69f6cb6dbadb69a6fb6de2db79b7eb6fb2dfe9b7db6fa2cb69f6cb6db3fb6,
            0xba6dbedabdb79b6eb6dbadb69b6db6fa2cb69bfcb7db2df69eedbeda3fb69f6c,
            0xbedb2db69b6db6deacbe9b6eb6ff2df69afdb6fa2df69b6cbedb2db6bf6db6da,
            0x3cb7bb6eb6dfadb69a6fb6da2df69b6cb6fb2fb69bedbfda3cb6bf6cbedb3db6,
            0x9a6fb6da2dbf9b7cb6df2dfe9bedb7fa2cf69becb6db3db69a6dbedaadb6bb6e,
            0xb6df2dbe9b6fb6de2cb69becb6db2ff69e6db7da3fb6bb6cbedb3db6bb6db6de,
            0x2cb69b7eb6fb2dbe9afdb7da2ff69becb6db2db6bb6db6dabcb79b6cb6dfadbe,
            0x9a7fb6de2dbe9b6cb6db2db69fedbeda2eb6bf6cb6dbbdb6ba6db6da2dbe9b6c
          ]))
    (packedWordAppend 5280
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6ff2df69b7db7fa2eb6,
            0x9fecb7db2fb69a6db6da2db7bb6eb6dbadbe9b7db6fe2cbe9b7cb6db2fb69a6d,
            0xbfda3db69f6cbedbadb6bb6db6daacb69b7cb6db2dfe9aedb6fa2ff69f6cbedb,
            0x2fb69f6db6daacb69b6eb6df2db69a7fb6fa2dfe9b7cb6fb2db69f6db6da3eb6,
            0xbb6cbedbbdb69a6fb6daadb79b6cb6fb2db69bfdb7da2cf69fecbedb3fb69e6d,
            0xbeda2db79b6cb6dfadbe9b6fb6fe2cf69bfcb6fb2df69a6dbeda2db6bf6cb6db,
            0x3db6bb6fb6deacb79b6eb6db2df69a6db7fa2fb69becbedb3db6bf6dbeda3cb6,
            0x9b6eb6db2dbe9a7db6de2dfe9becb6fb2df69bedb6da3cb69b6cbedbadb6ba6f,
            0xb6de2dbf9b6eb6df2db69bedb6da2ef69f6cb7db3fb6ba6dbeda3db6bb6cb6df,
            0x2db69b7fb6fa2cbe9bfcb7db2ff69aedb7da2db6bb6cb6dbbdb69b6db6deacbe,
            0x9b7eb6df2dbe9a6db7da2db69fecbedb2fb6bf6db6dabcb6bb6cb6db2dbe9a6d
          ]
        freelyPackedNat%[
            0xb6fe2df69b7cb6fb2fb6,
            0x9fedb7da2eb69b6cb6db2db6ba6fb6daadbf9b7cb6ff2dbe9b7db6da2eb69b6c,
            0xbfdb3db69e6dbedaadb7bb6cb6dbadb69b7db6da2cfe9becb6fb2ff69e6dbfda,
            0x2fb69f6cb6dbadb69b6fb6de2cb79b7eb6fb2dfe9a7db6fa2db69f6cb6db3fb6,
            0xbb6dbedabcb79b6eb6dbadb69a6db6fa2db69bfcb6db2df69fedbeda3eb69f6c,
            0xbedb2db69a6db6deadbe9b6eb6ff2df69bfdb6fa2cf69b6cbedb2db6be6db6da,
            0x3db7bb6eb6dfadb69b6fb6da2cf69b6cb7fb2fb69aedbfda3db6bf6cbedb3db6,
            0x9b6fb6da2cbf9b7cb6df2dfe9aedb7fa2df69becb6db3db69b6dbedaacb6bb6e,
            0xb6df2dbe9a6fb6de2db69becb6db2ff69f6db7da3eb6bb6cbedb3db6ba6db6de,
            0x2db69b7eb6fb2dbe9bfdb7da2ef69becb7db2db6ba6db6dabdb79b6cb6dfadbe,
            0x9b7fb6de2cbe9b6cb7db2db69eedbeda2fb6bf6cb6dbbdb6bb6db6da2cbe9b6c
          ])
      (packedWordAppend 2640
        freelyPackedNat%[
            0xb6ff2df69a7db7fa2fb6,
            0x9fecb6db2fb69b6db6da2cb7bb6eb6dbadbe9a7db6fe2dbe9b7cb6db2fb69b6d,
            0xbfda3cb69f6cbedbadb6ba6db6daadb69b7cb6db2dfe9bedb6fa2ef69f6cbfdb,
            0x2fb69e6db6daadb69b6eb6df2db69b7fb6fa2cfe9b7cb6fb2db69e6db6da3fb6,
            0xbb6cbedbbdb69b6fb6daacb79b6cb6fb2db69afdb7da2df69fecbedb3fb69f6d,
            0xbeda2cb79b6cb6dfadbe9a6fb6fe2df69bfcb6fb2df69b6dbeda2cb6bf6cb6db,
            0x3db6ba6fb6deadb79b6eb6db2df69b6db7fa2eb69becbfdb3db6be6dbeda3db6,
            0x9b6eb6db2dbe9b7db6de2cfe9becb7fb2df69aedb6da3db69b6cbedbadb6bb6f,
            0xb6de2cbf9b6eb6df2db69aedb6da2ff69f6cb6db3fb6bb6dbeda3cb6bb6cb6df,
            0x2db69a7fb6fa2dbe9bfcb6db2ff69bedb7da2cb6bb6cb6dbbdb69a6db6deadbe,
            0x9b7eb6df2dbe9b6db7da2cb69fecbedb2fb6be6db6dabdb6bb6cb6db2dbe9b6d
          ]
        freelyPackedNat%[
            0xb6fe2cf69b7cb7fb2fb6,
            0x9eedb7da2fb69b6cb6db2db6bb6fb6daacbf9b7cb6ff2dbe9a7db6da2fb69b6c,
            0xbedb3db69f6dbedaacb7bb6cb6dbadb69a7db6da2dfe9becb6fb2ff69f6dbfda,
            0x2eb69f6cb6dbadb69a6fb6de2db79b7eb6fb2dfe9b7db6fa2cb69f6cb6db3fb6,
            0xba6dbedabdb79b6eb6dbadb69b6db6fa2cb69bfcb7db2df69eedbeda3fb69f6c,
            0xbedb2db69b6db6deacbe9b6eb6ff2df69afdb6fa2df69b6cbedb2db6bf6db6da,
            0x3cb7bb6eb6dfadb69a6fb6da2df69b6cb6fb2fb69bedbfda3cb6bf6cbedb3db6,
            0x9a6fb6da2dbf9b7cb6df2dfe9bedb7fa2cf69becb6db3db69a6dbedaadb6bb6e,
            0xb6df2dbe9b6fb6de2cb69becb6db2ff69e6db7da3fb6bb6cbedb3db6bb6db6de,
            0x2cb69b7eb6fb2dbe9afdb7da2ff69becb6db2db6bb6db6dabcb79b6cb6dfadbe,
            0x9a7fb6de2dbe9b6cb6db2db69fedbeda2eb6bf6cb6dbbdb6ba6db6da2dbe9b6c
          ])))
/-- The packed integer data used for split prime 26 depth 64 d 3 d 55 fourteen mask required. -/
def splitPrime26Depth64D3D55FourteenMaskRequired : ℕ :=
  freelyPackedNat%[
      0x4000400040004000,
      41 × 0x4000400040004000400040004000400040004000400040004000400040004000
    ]

/-- The packed integer data used for split prime 26 depth 64 d 3 d 55 fourteen mask test. -/
def splitPrime26Depth64D3D55FourteenMaskTest (j : Fin 21120) : Bool :=
  (splitPrime26Depth64D3D55FourteenMaskDoubled.testBit j.val ==
      splitPrime26Depth64D3D55FourteenMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth64D3D55FourteenMaskRequired.testBit (j.val % 10560) ==
      splitPrime26Depth64D3D55FourteenMaskGuard (j.val % 10560))

theorem splitPrime26Depth64D3D55FourteenMaskGuard_of_squarefree (r : Fin 10560)
    (hs : Squarefree (Nat.gcd r.val 10560)) (hz : r.val % 16 = 14) :
    splitPrime26Depth64D3D55FourteenMaskGuard r.val = true :=
  decide_eq_true
    ⟨hz,
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime26Depth64D3D55FourteenMaskPeriod (x y : ℤ) (h : x % 10560 = y % 10560) :
    splitPrime26Depth64D3D55FourteenMaskGood x =
      splitPrime26Depth64D3D55FourteenMaskGood y :=
  splitPrime26Depth64D3D55.intGood_congr x y h

end Freely290
