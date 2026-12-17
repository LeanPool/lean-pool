/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height7.Orders21To120
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height7.Orders121To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height7.Orders221To320
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height7.Orders321To420
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height7.Orders421To484

/-! # Support check at order 484 and height 7 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell484b7_check : cell484b7.check targets528 = true := by
  apply Cell.check_of_window (by decide +kernel) (by decide +kernel)
  exact (@Cell.window_append cell484b7 targets528 21 100 364
      cell484b7Through120
      (@Cell.window_append cell484b7 targets528 121 100 264
        cell484b7Through220
        (@Cell.window_append cell484b7 targets528 221 100 164
          cell484b7Through320
          (@Cell.window_append cell484b7 targets528 321 100 64
            cell484b7Through420
            cell484b7Through484))))

end LiebAll.Cycles.Bands
