/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.NineteenMaskMultipleData

/-! # Nineteen mask multiple words 048 -/


@[expose] public section
namespace Freely290

theorem nineteenMaskMultipleT48 : finiteBoolTile nineteenMaskMultipleTest 6 3072 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT49 : finiteBoolTile nineteenMaskMultipleTest 6 3136 = true :=
  by decide +kernel

end Freely290
