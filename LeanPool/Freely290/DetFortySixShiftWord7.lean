/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetFortySixNaturalCases
public import LeanPool.Freely290.DetFortySixTransferMod7

/-! # Det forty six shift word 7 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for det forty six shift word 7. -/
def detFortySixShiftWord7 : DetFortySixTransferAt 7 where
  good := detFortySixTransferMod7Good
  good_mod x y h := by
    change x % (7 : ℤ) = y % 7 at h
    simp only [detFortySixTransferMod7Good,h]
  transfer := detFortySixTransferMod7_represents

end Freely290
