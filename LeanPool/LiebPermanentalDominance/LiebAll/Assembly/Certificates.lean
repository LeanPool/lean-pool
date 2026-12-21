/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Payments
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify

/-!
# Coverage and payments for the width argument

`regions` lists the covered shape ranges by width. The `Prices.Band` modules pair each region with
its mesh denominator, reserve and integer payment allocations. The names `paymentQRegionJ`
correspond to the upstream names `pQ_J`.

To revise a certificate, choose the region and mesh as in “Verification and coverage of the width
certificates” in the all-orders manuscript. Supply a common denominator for the reserve and
payments, then verify `priceCheck` with `decide +kernel`. It checks each coefficient's budget and
the comparison for each even strip size. Update `regions` when the covered shape range changes.

Build `LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Certificates` to check the match between
regions and payments and recheck early and late coverage.
-/

public section
namespace Lieb.AllOrders
open LiebAll.PricesData

theorem validSchedule : ValidSchedule :=
  ⟨payments_realized, early_all, late_all⟩

end Lieb.AllOrders
