/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull.InitialCheck

/-! # First choice 2 at width sixteen -/

public section

namespace LiebAll.Rank

theorem width16Choice2 : initialCheck 16 9 4200 600 7 2 1 = true := by
  decide +kernel

end LiebAll.Rank
