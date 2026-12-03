/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 070 medium part 04

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped070MediumTile16 :
    finiteBoolTile candidate23IndexedGrouped070MediumCheck 3 128 = true := by
  decide +kernel
theorem candidate23IndexedGrouped070MediumTile17 :
    finiteBoolTile candidate23IndexedGrouped070MediumCheck 3 136 = true := by
  decide +kernel
theorem candidate23IndexedGrouped070MediumTile18 :
    finiteBoolTile candidate23IndexedGrouped070MediumCheck 3 144 = true := by
  decide +kernel
theorem candidate23IndexedGrouped070MediumTile19 :
    finiteBoolTile candidate23IndexedGrouped070MediumCheck 3 152 = true := by
  decide +kernel

end Freely290
