/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Slots
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Quadratic

/-! # Width eighteen at height eleven -/
public section
namespace LiebAll.Rank
open Finset

theorem fourth_slots : slots 18 10 4 7200 20 = true := by decide +kernel

theorem fourth_cap :
    4/(27*(19/20)^2) * quadraticCap 18 10 4 (13/50) 2 (Icc 8 34) * (7200:ℚ) ≤
      ((18:ℕ).choose 4 : ℚ) := by decide +kernel

end LiebAll.Rank
