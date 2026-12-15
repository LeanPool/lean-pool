/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime28Depth16D33AllMaskData

/-! # Split prime 28 depth 16 d33 all mask words 012

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime28Depth16D33AllMaskT12 :
    finiteBoolTile splitPrime28Depth16D33AllMaskTest 6 768 = true := by decide +kernel
theorem splitPrime28Depth16D33AllMaskT13 :
    finiteBoolTile splitPrime28Depth16D33AllMaskTest 6 832 = true := by decide +kernel
theorem splitPrime28Depth16D33AllMaskT14 :
    finiteBoolTile splitPrime28Depth16D33AllMaskTest 6 896 = true := by decide +kernel
theorem splitPrime28Depth16D33AllMaskT15 :
    finiteBoolTile splitPrime28Depth16D33AllMaskTest 6 960 = true := by decide +kernel
theorem splitPrime28Depth16D33AllMaskT16 :
    finiteBoolTile splitPrime28Depth16D33AllMaskTest 6 1024 = true := by decide +kernel

end Freely290
