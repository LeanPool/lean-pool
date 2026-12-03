/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.NineteenMultipleNaturalTailCertificate
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Nineteen mask unit data -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for nineteen mask unit good. -/
def nineteenMaskUnitGood (z : ℤ) : Bool :=
  decide (oneTwoThreeCrossNineteenUnionGoodResidue z)
/-- The packed integer data used for nineteen mask unit guard. -/
def nineteenMaskUnitGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for nineteen mask unit doubled. -/
def nineteenMaskUnitDoubled : ℕ :=
  0xbffffff7ffffb7ff7fbffbffffff7ffffb7ff7fbff
/-- The packed integer data used for nineteen mask unit required. -/
def nineteenMaskUnitRequired : ℕ :=
  0xeeeeeeeeeeeeeeeeeeeee

/-- The packed integer data used for nineteen mask unit test. -/
def nineteenMaskUnitTest (j : Fin 168) : Bool :=
  (nineteenMaskUnitDoubled.testBit j.val == nineteenMaskUnitGood (j.val : ℤ)) &&
    (nineteenMaskUnitRequired.testBit (j.val % 84) == nineteenMaskUnitGuard (j.val % 84))

theorem nineteenMaskUnitMod (x y : ℤ) (h : x % 84 = y % 84) :
    nineteenMaskUnitGood x = nineteenMaskUnitGood y :=
  by
  unfold nineteenMaskUnitGood
  exact decide_eq_decide.mpr ⟨nineteenUnionGood_of_mod h.symm, nineteenUnionGood_of_mod h⟩

end Freely290
