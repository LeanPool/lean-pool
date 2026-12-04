/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed grouped 066 medium part 01

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped066MediumTile4 :
    finiteBoolTile candidate25IndexedGrouped066MediumCheck 3 32 = true := by
  decide +kernel
theorem candidate25IndexedGrouped066MediumTile5 :
    finiteBoolTile candidate25IndexedGrouped066MediumCheck 3 40 = true := by
  decide +kernel
theorem candidate25IndexedGrouped066MediumTile6 :
    finiteBoolTile candidate25IndexedGrouped066MediumCheck 3 48 = true := by
  decide +kernel
theorem candidate25IndexedGrouped066MediumTile7 :
    finiteBoolTile candidate25IndexedGrouped066MediumCheck 3 56 = true := by
  decide +kernel

end Freely290
