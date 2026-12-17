/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicVisit

/-! # Full-strip check at width 16 and rank nine -/

public section

namespace LiebAll.Rank

theorem leaves_9_16 : cubicFull 16 9 4200 600 7 = true := by decide +kernel

end LiebAll.Rank
