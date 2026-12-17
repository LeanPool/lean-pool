/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell528Height5.Orders21To120
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell528Height5.Orders121To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell528Height5.Orders221To320
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell528Height5.Orders321To420
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell528Height5.Orders421To520
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528.Cell528Height5.Orders521To528

/-! # Support check at order 528 and height 5 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell528b5_check : cell528b5.check targets528 = true := by
  apply Cell.check_of_window (by decide +kernel) (by decide +kernel)
  exact (@Cell.window_append cell528b5 targets528 21 100 408
      cell528b5Through120
      (@Cell.window_append cell528b5 targets528 121 100 308
        cell528b5Through220
        (@Cell.window_append cell528b5 targets528 221 100 208
          cell528b5Through320
          (@Cell.window_append cell528b5 targets528 321 100 108
            cell528b5Through420
            (@Cell.window_append cell528b5 targets528 421 100 8
              cell528b5Through520
              cell528b5Through528)))))

end LiebAll.Cycles.Bands
