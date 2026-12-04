/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.NineteenMaskUnitData

/-! # Nineteen mask unit words 000 -/

@[expose] public section
namespace Freely290

theorem nineteenMaskUnitT0 : finiteBoolTile nineteenMaskUnitTest 6 0=true := by decide +kernel
theorem nineteenMaskUnitT1 : finiteBoolTile nineteenMaskUnitTest 6 64=true := by decide +kernel
theorem nineteenMaskUnitT2 : finiteBoolTile nineteenMaskUnitTest 6 128=true := by decide +kernel

end Freely290
