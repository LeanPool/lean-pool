/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 042 medium part 00

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped042MediumTile0 :
    finiteBoolTile candidate23IndexedGrouped042MediumCheck 3 0 = true := by decide +kernel
theorem candidate23IndexedGrouped042MediumTile1 :
    finiteBoolTile candidate23IndexedGrouped042MediumCheck 3 8 = true := by decide +kernel
theorem candidate23IndexedGrouped042MediumTile2 :
    finiteBoolTile candidate23IndexedGrouped042MediumCheck 3 16 = true := by
  decide +kernel
theorem candidate23IndexedGrouped042MediumTile3 :
    finiteBoolTile candidate23IndexedGrouped042MediumCheck 3 24 = true := by
  decide +kernel

end Freely290
