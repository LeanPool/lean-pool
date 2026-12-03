/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed grouped 030 micro part 06

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped030MicroTile24 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 192 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile25 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 200 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile26 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 208 = true := by
  decide +kernel
theorem candidate25IndexedGrouped030MicroTile27 :
    finiteBoolTile candidate25IndexedGrouped030MicroCheck 3 216 = true := by
  decide +kernel

end Freely290
