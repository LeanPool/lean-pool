/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height5.Orders21To120
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height5.Orders121To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height5.Orders221To320
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height5.Orders321To420
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell484Height5.Orders421To484

/-! # Support check at order 484 and height 5 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell484b5_check : cell484b5.check targets528 = true := by
  apply Cell.check_of_window (by decide +kernel) (by decide +kernel)
  exact (@Cell.window_append cell484b5 targets528 21 100 364
      cell484b5Through120
      (@Cell.window_append cell484b5 targets528 121 100 264
        cell484b5Through220
        (@Cell.window_append cell484b5 targets528 221 100 164
          cell484b5Through320
          (@Cell.window_append cell484b5 targets528 321 100 64
            cell484b5Through420
            cell484b5Through484))))

end LiebAll.Cycles.Bands
