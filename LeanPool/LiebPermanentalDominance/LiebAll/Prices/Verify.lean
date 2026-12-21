/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.EarlyBands
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.LateBands11To32
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.LateBands33To55
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Verify.LateBands56To78

/-! # Every violation of a width target lands in a certified region -/

public section

namespace LiebAll.PricesData

theorem late_all (r : ℕ) (hr : 11 ≤ r) (hs : r ≤ 78) : late regions r = true := by
  by_cases h : r ≤ 32
  · exact late_11_to_32 r hr h
  by_cases h' : r ≤ 55
  · exact late_33_to_55 r (by omega) h'
  exact late_56_to_78 r (by omega) hs

end LiebAll.PricesData
