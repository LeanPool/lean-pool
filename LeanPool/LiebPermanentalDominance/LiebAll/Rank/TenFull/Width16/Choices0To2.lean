/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width16.Choices0To2.Choice0
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width16.Choices0To2.Choice1
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.Width16.Choices0To2.Choice2

/-! # First choices zero through two at width sixteen -/

public section

namespace LiebAll.Rank

theorem width16Choices0To2 : initialCheck 16 9 4200 600 7 0 3 = true := by
  exact @initialCheck_append 16 9 4200 600 7 0 2 1
    (@initialCheck_append 16 9 4200 600 7 0 1 1 width16Choice0 width16Choice1)
    width16Choice2

end LiebAll.Rank
