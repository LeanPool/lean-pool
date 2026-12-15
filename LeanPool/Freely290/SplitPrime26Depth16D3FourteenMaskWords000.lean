/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime26Depth16D3FourteenMaskData

/-! # Split prime 26 depth 16 d3 fourteen mask words 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime26Depth16D3FourteenMaskT0 :
    finiteBoolTile splitPrime26Depth16D3FourteenMaskTest 6 0 = true := by decide +kernel
theorem splitPrime26Depth16D3FourteenMaskT1 :
    finiteBoolTile splitPrime26Depth16D3FourteenMaskTest 6 64 = true := by decide +kernel

end Freely290
