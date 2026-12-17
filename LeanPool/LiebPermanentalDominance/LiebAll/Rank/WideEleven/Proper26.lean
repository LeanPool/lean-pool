/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Certificate

/-! # Proper-strip check at width 26 and rank ten -/

public section

namespace LiebAll.Rank

theorem proper_10_26 : properCheck 26 10 10 = true := by decide +kernel

end LiebAll.Rank
