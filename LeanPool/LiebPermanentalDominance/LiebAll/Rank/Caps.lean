/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Envelope

/-! # Caps and proper strips at widths twenty and twenty-two -/
public section
namespace LiebAll.Rank
open Finset

theorem proper_10_20 : properCheck 20 10 10 = true := by decide +kernel
theorem proper_10_22 : properCheck 22 10 10 = true := by decide +kernel
theorem cubic_10_20 : cubicCheck 20 10 710 0 1 = true := by decide +kernel
theorem cubic_10_22 : cubicCheck 22 10 760 0 1 = true := by decide +kernel

theorem cap_20 : cap 20 10 (Icc 10 38) ≤ 71/5 := by decide +kernel
theorem cap_22 : cap 22 10 (Icc 12 42) ≤ 71/5 := by decide +kernel

end LiebAll.Rank
