/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.WideProbe22Interval

/-! # ProductRange268503344130Interval

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductRange268503344130
theorem covered : SmallGoldbach.Covered 268503344130 269040215042 :=
  SmallGoldbach.WideProbe22.covered
end SmallGoldbach.ProductRange268503344130
