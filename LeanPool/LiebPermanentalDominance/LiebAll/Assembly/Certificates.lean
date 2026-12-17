/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Payments
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify

/-! # Coverage and payments for the width argument -/

public section
namespace Lieb.AllOrders
open LiebAll.PricesData

theorem validSchedule : ValidSchedule :=
  ⟨payments_realized, early_all, late_all⟩

end Lieb.AllOrders
