/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Targets

/-! # Support comparisons through order 171 -/

public section

namespace LiebAll.Cycles.Bands

private theorem part0 : checks to171 targets171 0 28 = true := by
  decide +kernel

private theorem part28 : checks to171 targets171 28 28 = true := by
  decide +kernel

private theorem part56 : checks to171 targets171 56 28 = true := by
  decide +kernel

private theorem part84 : checks to171 targets171 84 1 = true := by
  decide +kernel

theorem accepts171 (j : ℕ) (hj : j < 85) : accepts to171 targets171 j = true := by
  by_cases h0 : j < 28
  · exact (checks_iff _ _ _ _).mp part0 j (by omega) h0
  by_cases h28 : j < 56
  · exact (checks_iff _ _ _ _).mp part28 j (by omega) h28
  by_cases h56 : j < 84
  · exact (checks_iff _ _ _ _).mp part56 j (by omega) h56
  exact (checks_iff _ _ _ _).mp part84 j (by omega) hj

end LiebAll.Cycles.Bands
