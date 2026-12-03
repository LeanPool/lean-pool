/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed grouped 102 small part 00

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped102SmallTile0 :
    finiteBoolTile candidate25IndexedGrouped102SmallCheck 3 0 = true := by decide +kernel
theorem candidate25IndexedGrouped102SmallTile1 :
    finiteBoolTile candidate25IndexedGrouped102SmallCheck 3 8 = true := by decide +kernel

end Freely290
