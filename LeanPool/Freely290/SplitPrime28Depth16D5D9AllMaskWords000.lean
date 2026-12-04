/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskData

/-! # Split prime 28 depth 16 d5 d9 all mask words 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime28Depth16D5D9AllMaskT0 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 0 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT1 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 64 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT2 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 128 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT3 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 192 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT4 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 256 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT5 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 320 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT6 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 384 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT7 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 448 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT8 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 512 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT9 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 576 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT10 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 640 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT11 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 704 = true := by decide +kernel

end Freely290
