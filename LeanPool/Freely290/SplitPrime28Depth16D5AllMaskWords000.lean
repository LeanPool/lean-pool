/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskData

/-! # Split prime 28 depth 16 d5 all mask words 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime28Depth16D5AllMaskT0 :
    finiteBoolTile splitPrime28Depth16D5AllMaskTest 6 0 = true := by decide +kernel
theorem splitPrime28Depth16D5AllMaskT1 :
    finiteBoolTile splitPrime28Depth16D5AllMaskTest 6 64 = true := by decide +kernel
theorem splitPrime28Depth16D5AllMaskT2 :
    finiteBoolTile splitPrime28Depth16D5AllMaskTest 6 128 = true := by decide +kernel

end Freely290
