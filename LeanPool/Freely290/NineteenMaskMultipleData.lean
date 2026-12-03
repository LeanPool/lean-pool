/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.NineteenMultipleNaturalTailCertificate
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Nineteen mask multiple data -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for nineteen mask multiple good. -/
def nineteenMaskMultipleGood (z : ℤ) : Bool :=
  decide (NineteenMultipleGood z)
/-- The packed integer data used for nineteen mask multiple guard. -/
def nineteenMaskMultipleGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0 ∧ r % 19 ≠ 0)
/-- The packed integer data used for nineteen mask multiple doubled. -/
def nineteenMaskMultipleDoubled : ℕ :=
  freelyPackedNat%[
      0x615e4c2bc9857910af2615e4c2b898,
      0x179308b2615c4c2bc9857930af0215e4c2bc9853930ad2611e4c29c9857930ab,
      0x2415c0c2bc9857930af2215e4c2bc9857930af2611e4c2989857930af2615e0c,
      0x0bc9857930af2615a4c2bc9853930ad2615e482b89857930af2415e4c2bc9855,
      0x930af2615e4c2bc9853910ad2615e4c2bc98179308f2415e4c0bc9857930af06,
      0x15a4c2bc9857930af2615e482bc9857930ab2615c4c0bc9855930af2215a4c2b,
      0xc9857910af2611e4829c98179308f2615e0c2bc9855930af0615e4c2bc985791,
      0x0af2615e4c2b898179308b2615c4c2bc9857930af0215e4c2bc9853930ad2611,
      0xe4c29c9857930ab2415c0c2bc9857930af2215e4c2bc9857930af2611e4c2989,
      0x857930af2615e0c0bc9857930af2615a4c2bc9853930ad2615e482b89857930a,
      0xf2415e4c2bc9855930af2615e4c2bc9853910ad2615e4c2bc98179308f2415e4,
      0xc0bc9857930af0615a4c2bc9857930af2615e482bc9857930ab2615c4c0bc985,
      0x5930af2215a4c2bc9857910af2611e4829c98179308f2615e0c2bc9855930af0
    ]
/-- The packed integer data used for nineteen mask multiple required. -/
def nineteenMaskMultipleRequired : ℕ :=
  freelyPackedNat%[
      0xeeeeceeeeaeeee6,
      0xeeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeee,
      0xeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeea,
      0xeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6ee,
      0xeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeec,
      0xeeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaee,
      0xee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeeeeeeeceeeeaeeee6eeee
    ]

/-- The packed integer data used for nineteen mask multiple test. -/
def nineteenMaskMultipleTest (j : Fin 3192) : Bool :=
  (nineteenMaskMultipleDoubled.testBit j.val == nineteenMaskMultipleGood (j.val : ℤ)) &&
    (nineteenMaskMultipleRequired.testBit (j.val % 1596) ==
      nineteenMaskMultipleGuard (j.val % 1596))

theorem nineteenMaskMultipleMod (x y : ℤ) (h : x % 1596 = y % 1596) :
    nineteenMaskMultipleGood x = nineteenMaskMultipleGood y :=
  by
  unfold nineteenMaskMultipleGood
  exact
    decide_eq_decide.mpr
      ⟨nineteenMultipleGood_of_mod h.symm, nineteenMultipleGood_of_mod h⟩

end Freely290
