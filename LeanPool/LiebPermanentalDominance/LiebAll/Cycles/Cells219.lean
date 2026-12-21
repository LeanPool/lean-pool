/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData

/-! # Moment and hook comparisons in the band ending at order 219 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell211h12_check : cell211h12.check targets219 = true := by
  decide +kernel

theorem cell211h13_check : cell211h13.check targets219 = true := by
  decide +kernel

theorem cell211h14_check : cell211h14.check targets219 = true := by
  decide +kernel

theorem cell219h12_check : cell219h12.check targets219 = true := by
  decide +kernel

theorem cell219h13_check : cell219h13.check targets219 = true := by
  decide +kernel

theorem cell219h14_check : cell219h14.check targets219 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
