/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 054 medium part 02

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped054MediumTile8 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 64 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MediumTile9 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 72 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MediumTile10 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 80 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MediumTile11 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 88 = true := by
  decide +kernel

end Freely290
