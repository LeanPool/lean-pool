/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval

/-! # ProductRange267429602306Interval

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductRange267429602306
theorem covered : SmallGoldbach.Covered 267429602306 267966473218 :=
  SmallGoldbach.WideProbe20.covered
end SmallGoldbach.ProductRange267429602306
