/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.FirstStep

/-! # First search choices 0 through 1 -/

public section

namespace LiebAll.Rank.Twelve

theorem width12Choice0To1 : checkOffsets (firstChoice remaining) 0 2 = true := by
  decide +kernel

end LiebAll.Rank.Twelve
