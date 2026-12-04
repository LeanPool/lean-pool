/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.NineteenMaskMultipleData

/-! # Nineteen mask multiple words 012 -/


@[expose] public section
namespace Freely290

theorem nineteenMaskMultipleT12 : finiteBoolTile nineteenMaskMultipleTest 6 768 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT13 : finiteBoolTile nineteenMaskMultipleTest 6 832 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT14 : finiteBoolTile nineteenMaskMultipleTest 6 896 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT15 : finiteBoolTile nineteenMaskMultipleTest 6 960 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT16 : finiteBoolTile nineteenMaskMultipleTest 6 1024 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT17 : finiteBoolTile nineteenMaskMultipleTest 6 1088 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT18 : finiteBoolTile nineteenMaskMultipleTest 6 1152 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT19 : finiteBoolTile nineteenMaskMultipleTest 6 1216 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT20 : finiteBoolTile nineteenMaskMultipleTest 6 1280 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT21 : finiteBoolTile nineteenMaskMultipleTest 6 1344 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT22 : finiteBoolTile nineteenMaskMultipleTest 6 1408 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT23 : finiteBoolTile nineteenMaskMultipleTest 6 1472 = true :=
  by decide +kernel

end Freely290
