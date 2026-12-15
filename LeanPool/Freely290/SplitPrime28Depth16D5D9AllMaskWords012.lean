/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskData

/-! # Split prime 28 depth 16 d5 d9 all mask words 012

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime28Depth16D5D9AllMaskT12 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 768 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT13 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 832 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT14 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 896 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT15 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 960 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT16 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1024 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT17 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1088 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT18 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1152 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT19 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1216 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT20 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1280 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT21 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1344 = true := by decide +kernel
theorem splitPrime28Depth16D5D9AllMaskT22 :
    finiteBoolTile splitPrime28Depth16D5D9AllMaskTest 6 1408 = true := by decide +kernel

end Freely290
