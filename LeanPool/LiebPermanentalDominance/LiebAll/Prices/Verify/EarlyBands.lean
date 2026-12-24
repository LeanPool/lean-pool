/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands.Bands11To15
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands.Bands16To20
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands.Bands21To25
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands.Bands26To29

/-! # Coverage for the early width bands -/

public section

namespace LiebAll.PricesData

theorem early_all (r : ℕ) (hr : 11 ≤ r) (hs : r ≤ 29) : early regions r = true := by
  by_cases h : r ≤ 15
  · exact early_11_to_15 r hr h
  by_cases h' : r ≤ 20
  · exact early_16_to_20 r (by omega) h'
  by_cases h'' : r ≤ 25
  · exact early_21_to_25 r (by omega) h''
  exact early_26_to_29 r (by omega) hs

end LiebAll.PricesData
