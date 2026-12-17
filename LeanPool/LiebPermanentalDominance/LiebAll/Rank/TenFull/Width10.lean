/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicVisit

/-! # Full-strip check at width 10 and rank nine -/

public section

namespace LiebAll.Rank

theorem leaves_9_10 : cubicFull 10 9 560 112 1 = true := by decide +kernel

end LiebAll.Rank
