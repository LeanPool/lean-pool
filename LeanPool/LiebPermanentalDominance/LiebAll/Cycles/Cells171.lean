/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData

/-! # Moment and hook comparisons in the band ending at order 171 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell144h12_check : cell144h12.check targets171 = true := by
  decide +kernel

theorem cell145h12_check : cell145h12.check targets171 = true := by
  decide +kernel

theorem cell146h12_check : cell146h12.check targets171 = true := by
  decide +kernel

theorem cell147h12_check : cell147h12.check targets171 = true := by
  decide +kernel

theorem cell151h12_check : cell151h12.check targets171 = true := by
  decide +kernel

theorem cell155h12_check : cell155h12.check targets171 = true := by
  decide +kernel

theorem cell163h12_check : cell163h12.check targets171 = true := by
  decide +kernel

theorem cell171h12_check : cell171h12.check targets171 = true := by
  decide +kernel

theorem cell171h13_check : cell171h13.check targets171 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
