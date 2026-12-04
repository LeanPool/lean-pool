/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetFortySixNaturalCases
public import LeanPool.Freely290.DetFortySixCompactTransfer19

/-! # Det forty six shift word 19 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for det forty six shift word 19. -/
def detFortySixShiftWord19 : DetFortySixTransferAt 19 where
  good := detFortySixCompactTransfer19Good
  good_mod x y h := by
    change x % (19 : ℤ) = y % 19 at h
    simp only [detFortySixCompactTransfer19Good,h]
  transfer := detFortySixCompactTransfer19_represents

end Freely290
