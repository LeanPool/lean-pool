/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 054 medium part 01

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped054MediumTile4 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 32 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MediumTile5 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 40 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MediumTile6 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 48 = true := by
  decide +kernel
theorem candidate23IndexedGrouped054MediumTile7 :
    finiteBoolTile candidate23IndexedGrouped054MediumCheck 3 56 = true := by
  decide +kernel

end Freely290
