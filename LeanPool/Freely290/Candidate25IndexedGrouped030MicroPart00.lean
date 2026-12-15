/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed grouped 030 micro part 00

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped030MicroTile0 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 0 = true := by decide +kernel
theorem candidate25IndexedGrouped030MicroTile1 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 8 = true := by decide +kernel
theorem candidate25IndexedGrouped030MicroTile2 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 16 = true := by decide +kernel
theorem candidate25IndexedGrouped030MicroTile3 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 24 = true := by decide +kernel

end Freely290
