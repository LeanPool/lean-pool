/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData

/-! # Moment and hook comparisons in the band ending at order 203 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell179h12_check : cell179h12.check targets203 = true := by
  decide +kernel

theorem cell179h13_check : cell179h13.check targets203 = true := by
  decide +kernel

theorem cell187h12_check : cell187h12.check targets203 = true := by
  decide +kernel

theorem cell187h13_check : cell187h13.check targets203 = true := by
  decide +kernel

theorem cell195h12_check : cell195h12.check targets203 = true := by
  decide +kernel

theorem cell195h13_check : cell195h13.check targets203 = true := by
  decide +kernel

theorem cell203h12_check : cell203h12.check targets203 = true := by
  decide +kernel

theorem cell203h13_check : cell203h13.check targets203 = true := by
  decide +kernel

theorem cell203h14_check : cell203h14.check targets203 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
