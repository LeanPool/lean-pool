/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.NineteenMaskMultipleData

/-! # Nineteen mask multiple words 024 -/


@[expose] public section
namespace Freely290

theorem nineteenMaskMultipleT24 : finiteBoolTile nineteenMaskMultipleTest 6 1536 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT25 : finiteBoolTile nineteenMaskMultipleTest 6 1600 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT26 : finiteBoolTile nineteenMaskMultipleTest 6 1664 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT27 : finiteBoolTile nineteenMaskMultipleTest 6 1728 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT28 : finiteBoolTile nineteenMaskMultipleTest 6 1792 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT29 : finiteBoolTile nineteenMaskMultipleTest 6 1856 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT30 : finiteBoolTile nineteenMaskMultipleTest 6 1920 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT31 : finiteBoolTile nineteenMaskMultipleTest 6 1984 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT32 : finiteBoolTile nineteenMaskMultipleTest 6 2048 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT33 : finiteBoolTile nineteenMaskMultipleTest 6 2112 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT34 : finiteBoolTile nineteenMaskMultipleTest 6 2176 = true :=
  by decide +kernel
theorem nineteenMaskMultipleT35 : finiteBoolTile nineteenMaskMultipleTest 6 2240 = true :=
  by decide +kernel

end Freely290
