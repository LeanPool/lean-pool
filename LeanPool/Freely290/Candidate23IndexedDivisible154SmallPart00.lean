/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Candidate23IndexedDivisible154SmallCatalogue
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 23 indexed divisible 154 small part 00

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23IndexedDivisible154SmallTile0 :
    finiteBoolTile candidate23IndexedDivisible154SmallCheck 3 0 = true := by
  decide +kernel

end Freely290
