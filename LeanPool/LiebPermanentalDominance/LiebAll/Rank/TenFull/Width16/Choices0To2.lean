/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.InitialCheck

/-! # First choices 0 through 2 at width 16 -/

public section

namespace LiebAll.Rank

theorem width16Choices0To2 :
    initialCheck 16 9 4200 600 7 0 3 = true := by
  decide +kernel

end LiebAll.Rank
