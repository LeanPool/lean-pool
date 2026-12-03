/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed grouped 054 micro part 01

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedGrouped054MicroTile4 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 32 = true := by decide +kernel
theorem candidate23IndexedGrouped054MicroTile5 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 40 = true := by decide +kernel
theorem candidate23IndexedGrouped054MicroTile6 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 48 = true := by decide +kernel
theorem candidate23IndexedGrouped054MicroTile7 :
    finiteBoolTile candidate23IndexedGrouped054MicroCheck 3 56 = true := by decide +kernel

end Freely290
