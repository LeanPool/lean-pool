/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width18.Choices0To2
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width18.Choices3To5
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width18.Choices6To8

/-! # Full-strip check at width 18 and rank nine -/

public section

namespace LiebAll.Rank

theorem leaves_9_18 : cubicFull 18 9 4200 600 7 = true := by
  apply cubicFull_of_initialCheck (by decide) (by decide)
  exact @initialCheck_append 18 9 4200 600 7 0 6 3
    (@initialCheck_append 18 9 4200 600 7 0 3 3 width18Choices0To2 width18Choices3To5)
    width18Choices6To8

end LiebAll.Rank
