/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTypes

/-! # Verification of the first three prices at width twelve -/
public section
namespace LiebAll.Rank.Twelve

theorem scan_checked : scan remaining = true := by decide +kernel

end LiebAll.Rank.Twelve
