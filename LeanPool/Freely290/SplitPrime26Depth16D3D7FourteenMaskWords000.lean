/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrime26Depth16D3D7FourteenMaskData

/-! # Split prime 26 depth 16 d3 d7 fourteen mask words 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem splitPrime26Depth16D3D7FourteenMaskT0 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 0 = true := by decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT1 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 64 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT2 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 128 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT3 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 192 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT4 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 256 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT5 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 320 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT6 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 384 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT7 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 448 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT8 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 512 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT9 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 576 = true := by
  decide +kernel
theorem splitPrime26Depth16D3D7FourteenMaskT10 :
    finiteBoolTile splitPrime26Depth16D3D7FourteenMaskTest 6 640 = true := by
  decide +kernel

end Freely290
