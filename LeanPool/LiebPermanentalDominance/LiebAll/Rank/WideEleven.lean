/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Certificate

/-! # The two widest exceptional widths at height eleven -/
public section
namespace LiebAll.Rank

theorem proper_10_26 : properCheck 26 10 10 = true := by decide +kernel
theorem full_10_26 : fullCheck 26 10 10 = true := by decide +kernel
theorem proper_10_24 : properCheck 24 10 10 = true := by decide +kernel
theorem full_10_24 : fullCheck 24 10 10 = true := by decide +kernel

end LiebAll.Rank
