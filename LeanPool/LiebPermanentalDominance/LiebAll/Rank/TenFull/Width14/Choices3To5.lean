/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.InitialCheck

/-! # First choices 3 through 5 at width 14 -/

public section

namespace LiebAll.Rank

theorem width14Choices3To5 :
    initialCheck 14 9 4200 600 7 3 3 = true := by
  decide +kernel

end LiebAll.Rank
