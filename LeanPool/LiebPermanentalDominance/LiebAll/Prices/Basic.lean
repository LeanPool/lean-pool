/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.PriceCheck

/-! # Width prices verified in the kernel -/

public section
namespace LiebAll.PricesData
open Cycles.Width

structure Checked where
  data : Prices
  valid : priceCheck data = true

end LiebAll.PricesData
