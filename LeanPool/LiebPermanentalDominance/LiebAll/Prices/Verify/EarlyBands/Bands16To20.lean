/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands.Bands16To17
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands.Bands18To20

/-! # Early width-band coverage for indices 16 through 20 -/

public section

namespace LiebAll.PricesData

theorem early_16_to_20 (r : ℕ) (hr : 16 ≤ r) (hs : r ≤ 20) : early regions r = true := by
  by_cases h : r ≤ 17
  · exact early_16_to_17 r hr h
  exact early_18_to_20 r (by omega) hs

end LiebAll.PricesData
