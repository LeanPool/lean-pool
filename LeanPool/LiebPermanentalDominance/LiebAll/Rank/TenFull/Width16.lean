/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width16.Choices0To2
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width16.Choices3To5
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width16.Choices6To8

/-! # Full-strip check at width 16 and rank nine -/

public section

namespace LiebAll.Rank

theorem leaves_9_16 : cubicFull 16 9 4200 600 7 = true := by
  apply cubicFull_of_initialCheck (by decide) (by decide)
  exact @initialCheck_append 16 9 4200 600 7 0 6 3
    (@initialCheck_append 16 9 4200 600 7 0 3 3 width16Choices0To2 width16Choices3To5)
    width16Choices6To8

end LiebAll.Rank
