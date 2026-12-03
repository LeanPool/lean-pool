/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed divisible 042 small part 00

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedDivisible042SmallTile0 :
    finiteBoolTile candidate23IndexedDivisible042SmallCheck 3 0 = true := by
  decide +kernel
theorem candidate23IndexedDivisible042SmallTile1 :
    finiteBoolTile candidate23IndexedDivisible042SmallCheck 3 8 = true := by
  decide +kernel
theorem candidate23IndexedDivisible042SmallTile2 :
    finiteBoolTile candidate23IndexedDivisible042SmallCheck 3 16 = true := by
  decide +kernel

end Freely290
