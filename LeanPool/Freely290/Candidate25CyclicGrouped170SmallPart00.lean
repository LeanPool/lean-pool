/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 cyclic grouped 170 small part 00

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CyclicGrouped170SmallTile0 :
    finiteBoolTile candidate25CyclicGrouped170SmallCheck 3 0 = true := by decide +kernel
theorem candidate25CyclicGrouped170SmallTile1 :
    finiteBoolTile candidate25CyclicGrouped170SmallCheck 3 8 = true := by decide +kernel
theorem candidate25CyclicGrouped170SmallTile2 :
    finiteBoolTile candidate25CyclicGrouped170SmallCheck 3 16 = true := by decide +kernel
theorem candidate25CyclicGrouped170SmallTile3 :
    finiteBoolTile candidate25CyclicGrouped170SmallCheck 3 24 = true := by decide +kernel

end Freely290
