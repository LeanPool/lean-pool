/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime26Depth16D7AllMaskData

/-! # Split prime 26 depth 16 d7 all mask words 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime26Depth16D7AllMaskT0 :
    finiteBoolTile splitPrime26Depth16D7AllMaskTest 6 0 = true := by decide +kernel
theorem splitPrime26Depth16D7AllMaskT1 :
    finiteBoolTile splitPrime26Depth16D7AllMaskTest 6 64 = true := by decide +kernel
theorem splitPrime26Depth16D7AllMaskT2 :
    finiteBoolTile splitPrime26Depth16D7AllMaskTest 6 128 = true := by decide +kernel
theorem splitPrime26Depth16D7AllMaskT3 :
    finiteBoolTile splitPrime26Depth16D7AllMaskTest 6 192 = true := by decide +kernel

end Freely290
