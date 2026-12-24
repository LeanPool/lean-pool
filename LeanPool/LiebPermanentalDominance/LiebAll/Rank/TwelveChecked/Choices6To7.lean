/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.FirstStep

/-! # First search choices 6 through 7 -/

public section

namespace LiebAll.Rank.Twelve

theorem width12Choice6To7 : checkOffsets (firstChoice remaining) 6 2 = true := by
  decide +kernel

end LiebAll.Rank.Twelve
