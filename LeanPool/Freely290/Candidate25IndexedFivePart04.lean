/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedFiveCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 25 indexed five part 04

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedFiveTile16 :
    finiteBoolTile candidate25IndexedFiveCheck 3 128 = true := by decide +kernel
theorem candidate25IndexedFiveTile17 :
    finiteBoolTile candidate25IndexedFiveCheck 3 136 = true := by decide +kernel
theorem candidate25IndexedFiveTile18 :
    finiteBoolTile candidate25IndexedFiveCheck 3 144 = true := by decide +kernel
theorem candidate25IndexedFiveTile19 :
    finiteBoolTile candidate25IndexedFiveCheck 3 152 = true := by decide +kernel

end Freely290
