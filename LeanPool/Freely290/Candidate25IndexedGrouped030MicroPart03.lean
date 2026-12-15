/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed grouped 030 micro part 03

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped030MicroTile12 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 96 = true := by decide +kernel
theorem candidate25IndexedGrouped030MicroTile13 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 104 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile14 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 112 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile15 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 120 = true := by
  decide +kernel

end Freely290
