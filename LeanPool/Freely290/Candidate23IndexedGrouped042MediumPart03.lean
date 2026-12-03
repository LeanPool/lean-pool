/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 042 medium part 03

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped042MediumTile12 :
    finiteBoolTile candidate23IndexedGrouped042MediumCheck 3 96 = true := by
  decide +kernel

end Freely290
