/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed grouped 030 micro part 05

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped030MicroTile20 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 160 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile21 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 168 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile22 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 176 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile23 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 184 = true := by
  decide +kernel

end Freely290
