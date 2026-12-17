/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.FirstStep

/-! # First search choices 2 through 3 -/

public section

namespace LiebAll.Rank.Twelve

theorem width12Choice2To3 : checkOffsets (firstChoice remaining) 2 2 = true := by
  decide +kernel

end LiebAll.Rank.Twelve
