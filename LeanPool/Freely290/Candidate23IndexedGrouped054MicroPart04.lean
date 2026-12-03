/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 054 micro part 04

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped054MicroTile16 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 128 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MicroTile17 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 136 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MicroTile18 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 144 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MicroTile19 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 152 = true := by
  decide +kernel

end Freely290
