/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime26Depth16D3D247
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 26 depth 16 d3 d247 fourteen mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 16 d 3 d 247 fourteen mask good. -/
def splitPrime26Depth16D3D247FourteenMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth16D3D247.intGood z
/-- The packed integer data used for split prime 26 depth 16 d 3 d 247 fourteen mask guard. -/
def splitPrime26Depth16D3D247FourteenMaskGuard (r : ℕ) : Bool :=
  decide (r % 16 = 14 ∧ r % 4 ≠ 0)
/-- The packed integer data used for split prime 26 depth 16 d 3 d 247 fourteen mask doubled. -/
def splitPrime26Depth16D3D247FourteenMaskDoubled : ℕ :=
  (packedWordAppend 11856
    (packedWordAppend 5928
      (packedWordAppend 2964
        freelyPackedNat%[
            0xb6da2cb69aecb6fa2eb69eecb6de2cf69a6cb,
            0x6da3eb69a6cb6fa2cb6ba7cb6da2cb69efcbeda2cfe9a6cb6da3cb6ba6eb6fea,
            0xcb69a6eb6daacb69e6cb6da2cbeba6eb6da2cf69e6cb6da2cb69a6cbefa2cb69,
            0xa7cb6fa2cb69aecb6de2ebe9a6cbede2eb69a7cb6fe2eb6ba6ebeda2cb69afcb,
            0x6da2cbe9a6cb6daaeb69a6cb6feacf69a6eb6da2cbe9aecb6da3cbebe6cb6da3,
            0xcbe9e6cb6fa2cbe9a6cbeda3cb69a6eb6fa2eb69a6cb6da2ef69a6cbedaacb69,
            0xa6cb6de2cb6ba7cb6da2cf6ba7cbedaacb6ba7cb6da3cf69a6cb6deacb69a6cb,
            0xeda2cbe9e7cb6da2cb6be6eb6da3eb69a6cb6de2cbe9aecbefa2cb69aecb6fa2,
            0xcb69a6cb6da2efe9aecb6da3cb69a7cb6da2cb69a7ebeda2cf69e6cbeda2cb6b,
            0xa6cb6daaeb69a6eb6daacf69e6cbedaacbe9aeeb6da2cb6be6cb6da2ef69a6cb,
            0x6faacb69a6cbefa3cb69afcb6da2eb6ba6cb6de2efe9a6cb6de2eb69a6cbeda2,
            0xeb69a7eb6de2cb69aecbedaacb69a6cb6dabcf69a6eb6fa2cf69a6cb6da2cbe9
          ]
        freelyPackedNat%[
            0xe7cb6da3cbe9e6eb6fa2cfe9e6cb6de3cb69a,
            0x6cb6fa2cb69a7eb6da2eb69e6cb6da2cfe9aecb6deacb69a7cb6da2eb6ba7ebe,
            0xda2cb6ba7cbeda2cf69a7cb6dabeb6ba6cb6de2cf69e6cb6da2cb69eeeb6da3c,
            0xb69a6eb6da2cbe9a6cb6faacb69aecb6fa3cb69a6eb6fa2eb6baecb6da2cbe9a,
            0x6cb6dabcb69a7cbefa2cb69a6ebede2cb6be6cb6daacbe9a7cb6dabef69a6cb6,
            0xdaacf69a6eb6daacb69efcb6da2cb6ba6eb6fa2cb69a6cb6fe3cb69aecbeda3c,
            0xb69a6cb6da2eb69e6cb6de2eb69aecbeda3eb69a7cb6de2cb69a6cbeda2cb69e,
            0xecb6daacf69a6cb6da3ef6ba6cb6fa2cb69e6cb6daacbe9efeb6da2cbe9e6eb6,
            0xda3cb69e6cb6feacbe9a6cb6da3cb69a6cb6da2cb6baecb6de2cf69aecb6da2e,
            0xb69a7cbefa2cb6ba7cbede2cf69afcbedaacbeba6cb6da2ef69a6cb6fe2cb69e,
            0x6ebeda2cb69afeb6da2cbe9a6cb6fa2eb69e6cb6febcb69a6cb6fa3cb69aecb6,
            0xfa2cb6be6cb6da2cbe9aecbeda2cb69a6cbede2cb6ba6eb6de2cb69a7cb6daac
          ])
      (packedWordAppend 2964
        freelyPackedNat%[
            0xf69a6cb6daacf6ba6eb6deacf69e6cb6da2cb,
            0x69a7eb6da2cb6ba6cb6fa3cf69a6cb6debcbe9a6cbeda2cb69a7cb6fa2eb6bee,
            0xcb6da2eb69aecb6de2cb69a6cbefa2eb69a6cb6de2cf69a6cb6da2cfeba6cb6d,
            0xa3cb6ba6cb6daacb69e6ebeda2cbe9e6eb6da3cb6be6eb6fa2ebe9a6cb6dabcb,
            0x69a6cbeda2cb69aeeb6da2cb6beecb6da2ef69a6cbedaacb69a7cbefe2cb69a7,
            0xcbede2cb6ba6cbeda2cfe9a7cb6da2eb6ba6eb6da2cb69a6eb6da2cbe9aecb6d,
            0xa2cb69e6cb6fa3cf69a6cb6fa3cbe9aecb6fa3cb69a7cb6da2cb69eecb6da2cf,
            0xe9a6cbede3cb69a6cb6fe2eb69a7eb6da2cf69e6cbedaacfeba6cb6daacf6ba6,
            0xcb6da2cf69a6ebedaacb69a7cb6da3cb69a6cb6da3ebe9a6cb6de2cbe9a6cb6f,
            0xa2cb69aeeb6da2eb69aecb6de2cbe9aecbedaaeb69a6cb6fe2cb69a6eb6da2cf,
            0x6baecb6da2cbeba7cb6dabcb69a6eb6fa2cf69e6ebeda2cb69e6eb6da2cbe9a6,
            0xeb6da3ef69e6cb6daacbe9aecb6da2cb69afcb6da2eb6ba6cb6da2cb69a6cbed
          ]
        freelyPackedNat%[
            0xe3cb69a7cbede2eb6ba6cbede2cf69e7cb6da,
            0x2cb6ba6cb6da3eb69a6eb6de2cb69a6cbedaacb69eecb6da3cb69a6eb6fa3efe,
            0x9a6cb6fa3cbe9a6cb6da3cb69afeb6fa2cb69e6cb6de2cb69a6cb6deaeb69a7c,
            0xb6da2eb69a6cbeda2cf6baecb6daacf6ba7cb6da2ef6ba6eb6faacb69a6cbeda,
            0x2cb69afcb6da3cbeba6cb6da2efe9e6cb6fe2cb69aecbeda3cb69afeb6da2cb6,
            0x9aecb6da2eb69aecb6debcb69a6cb6fa2eb6ba6cb6da2cb6be7cb6daacbe9a7c,
            0xb6da2cf69a6eb6de2cb69e6eb6daacbe9a7eb6da3cb69e6cb6da2cfe9a6cb6de,
            0xacb69aecb6da2cb69a7eb6fa2cb6ba6cb6de2cf69aecbedebeb69a6cbede2eb6,
            0x9a7cb6de2cb6beecbeda2cb69a7cb6da2cb69a6cb6faacb69e6cb6daacb69a6e,
            0xb6da3cbeba6cb6fa3cbe9e6cb6dabcbe9aecbefa2cb69a6eb6da2cb6be6cb6de,
            0x2ebe9a6cb6dabeb69a6cbeda2cb6ba6eb6de2cf6befcb6da2cf6ba7cb6daacb6,
            0xba6cb6fe2cf69a6cbedaacbe9a6cb6da2cbe9e6cb6fa2eb69e6cb6da3cb69aec
          ]))
    (packedWordAppend 5928
      (packedWordAppend 2964
        freelyPackedNat%[
            0xb6da2cb69aecb6fa2eb69eecb6de2cf69a6cb,
            0x6da3eb69a6cb6fa2cb6ba7cb6da2cb69efcbeda2cfe9a6cb6da3cb6ba6eb6fea,
            0xcb69a6eb6daacb69e6cb6da2cbeba6eb6da2cf69e6cb6da2cb69a6cbefa2cb69,
            0xa7cb6fa2cb69aecb6de2ebe9a6cbede2eb69a7cb6fe2eb6ba6ebeda2cb69afcb,
            0x6da2cbe9a6cb6daaeb69a6cb6feacf69a6eb6da2cbe9aecb6da3cbebe6cb6da3,
            0xcbe9e6cb6fa2cbe9a6cbeda3cb69a6eb6fa2eb69a6cb6da2ef69a6cbedaacb69,
            0xa6cb6de2cb6ba7cb6da2cf6ba7cbedaacb6ba7cb6da3cf69a6cb6deacb69a6cb,
            0xeda2cbe9e7cb6da2cb6be6eb6da3eb69a6cb6de2cbe9aecbefa2cb69aecb6fa2,
            0xcb69a6cb6da2efe9aecb6da3cb69a7cb6da2cb69a7ebeda2cf69e6cbeda2cb6b,
            0xa6cb6daaeb69a6eb6daacf69e6cbedaacbe9aeeb6da2cb6be6cb6da2ef69a6cb,
            0x6faacb69a6cbefa3cb69afcb6da2eb6ba6cb6de2efe9a6cb6de2eb69a6cbeda2,
            0xeb69a7eb6de2cb69aecbedaacb69a6cb6dabcf69a6eb6fa2cf69a6cb6da2cbe9
          ]
        freelyPackedNat%[
            0xe7cb6da3cbe9e6eb6fa2cfe9e6cb6de3cb69a,
            0x6cb6fa2cb69a7eb6da2eb69e6cb6da2cfe9aecb6deacb69a7cb6da2eb6ba7ebe,
            0xda2cb6ba7cbeda2cf69a7cb6dabeb6ba6cb6de2cf69e6cb6da2cb69eeeb6da3c,
            0xb69a6eb6da2cbe9a6cb6faacb69aecb6fa3cb69a6eb6fa2eb6baecb6da2cbe9a,
            0x6cb6dabcb69a7cbefa2cb69a6ebede2cb6be6cb6daacbe9a7cb6dabef69a6cb6,
            0xdaacf69a6eb6daacb69efcb6da2cb6ba6eb6fa2cb69a6cb6fe3cb69aecbeda3c,
            0xb69a6cb6da2eb69e6cb6de2eb69aecbeda3eb69a7cb6de2cb69a6cbeda2cb69e,
            0xecb6daacf69a6cb6da3ef6ba6cb6fa2cb69e6cb6daacbe9efeb6da2cbe9e6eb6,
            0xda3cb69e6cb6feacbe9a6cb6da3cb69a6cb6da2cb6baecb6de2cf69aecb6da2e,
            0xb69a7cbefa2cb6ba7cbede2cf69afcbedaacbeba6cb6da2ef69a6cb6fe2cb69e,
            0x6ebeda2cb69afeb6da2cbe9a6cb6fa2eb69e6cb6febcb69a6cb6fa3cb69aecb6,
            0xfa2cb6be6cb6da2cbe9aecbeda2cb69a6cbede2cb6ba6eb6de2cb69a7cb6daac
          ])
      (packedWordAppend 2964
        freelyPackedNat%[
            0xf69a6cb6daacf6ba6eb6deacf69e6cb6da2cb,
            0x69a7eb6da2cb6ba6cb6fa3cf69a6cb6debcbe9a6cbeda2cb69a7cb6fa2eb6bee,
            0xcb6da2eb69aecb6de2cb69a6cbefa2eb69a6cb6de2cf69a6cb6da2cfeba6cb6d,
            0xa3cb6ba6cb6daacb69e6ebeda2cbe9e6eb6da3cb6be6eb6fa2ebe9a6cb6dabcb,
            0x69a6cbeda2cb69aeeb6da2cb6beecb6da2ef69a6cbedaacb69a7cbefe2cb69a7,
            0xcbede2cb6ba6cbeda2cfe9a7cb6da2eb6ba6eb6da2cb69a6eb6da2cbe9aecb6d,
            0xa2cb69e6cb6fa3cf69a6cb6fa3cbe9aecb6fa3cb69a7cb6da2cb69eecb6da2cf,
            0xe9a6cbede3cb69a6cb6fe2eb69a7eb6da2cf69e6cbedaacfeba6cb6daacf6ba6,
            0xcb6da2cf69a6ebedaacb69a7cb6da3cb69a6cb6da3ebe9a6cb6de2cbe9a6cb6f,
            0xa2cb69aeeb6da2eb69aecb6de2cbe9aecbedaaeb69a6cb6fe2cb69a6eb6da2cf,
            0x6baecb6da2cbeba7cb6dabcb69a6eb6fa2cf69e6ebeda2cb69e6eb6da2cbe9a6,
            0xeb6da3ef69e6cb6daacbe9aecb6da2cb69afcb6da2eb6ba6cb6da2cb69a6cbed
          ]
        freelyPackedNat%[
            0xe3cb69a7cbede2eb6ba6cbede2cf69e7cb6da,
            0x2cb6ba6cb6da3eb69a6eb6de2cb69a6cbedaacb69eecb6da3cb69a6eb6fa3efe,
            0x9a6cb6fa3cbe9a6cb6da3cb69afeb6fa2cb69e6cb6de2cb69a6cb6deaeb69a7c,
            0xb6da2eb69a6cbeda2cf6baecb6daacf6ba7cb6da2ef6ba6eb6faacb69a6cbeda,
            0x2cb69afcb6da3cbeba6cb6da2efe9e6cb6fe2cb69aecbeda3cb69afeb6da2cb6,
            0x9aecb6da2eb69aecb6debcb69a6cb6fa2eb6ba6cb6da2cb6be7cb6daacbe9a7c,
            0xb6da2cf69a6eb6de2cb69e6eb6daacbe9a7eb6da3cb69e6cb6da2cfe9a6cb6de,
            0xacb69aecb6da2cb69a7eb6fa2cb6ba6cb6de2cf69aecbedebeb69a6cbede2eb6,
            0x9a7cb6de2cb6beecbeda2cb69a7cb6da2cb69a6cb6faacb69e6cb6daacb69a6e,
            0xb6da3cbeba6cb6fa3cbe9e6cb6dabcbe9aecbefa2cb69a6eb6da2cb6be6cb6de,
            0x2ebe9a6cb6dabeb69a6cbeda2cb6ba6eb6de2cf6befcb6da2cf6ba7cb6daacb6,
            0xba6cb6fe2cf69a6cbedaacbe9a6cb6da2cbe9e6cb6fa2eb69e6cb6da3cb69aec
          ])))
/-- The packed integer data used for split prime 26 depth 16 d 3 d 247 fourteen mask required. -/
def splitPrime26Depth16D3D247FourteenMaskRequired : ℕ :=
  freelyPackedNat%[
      0x40004000400040004000,
      46 × 0x4000400040004000400040004000400040004000400040004000400040004000
    ]

/-- The packed integer data used for split prime 26 depth 16 d 3 d 247 fourteen mask test. -/
def splitPrime26Depth16D3D247FourteenMaskTest (j : Fin 23712) : Bool :=
  (splitPrime26Depth16D3D247FourteenMaskDoubled.testBit j.val ==
      splitPrime26Depth16D3D247FourteenMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth16D3D247FourteenMaskRequired.testBit (j.val % 11856) ==
      splitPrime26Depth16D3D247FourteenMaskGuard (j.val % 11856))

theorem splitPrime26Depth16D3D247FourteenMaskGuard_of_squarefree (r : Fin 11856)
    (hs : Squarefree (Nat.gcd r.val 11856)) (hz : r.val % 16 = 14) :
    splitPrime26Depth16D3D247FourteenMaskGuard r.val = true :=
  decide_eq_true
    ⟨hz,
      (fun h ↦
        Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))⟩

theorem splitPrime26Depth16D3D247FourteenMaskPeriod (x y : ℤ)
    (h : x % 11856 = y % 11856) :
    splitPrime26Depth16D3D247FourteenMaskGood x =
      splitPrime26Depth16D3D247FourteenMaskGood y :=
  splitPrime26Depth16D3D247.intGood_congr x y h

end Freely290
