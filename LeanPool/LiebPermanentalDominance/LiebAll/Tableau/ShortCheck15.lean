/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders400
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders440
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck17
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 75 through 79 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test75 : input75.test 411035830686 cell400b7 targets400 = true := by
  decide +kernel

theorem test76 : input76.test 204955774086 cell400b7 targets400 = true := by
  decide +kernel

theorem test77 : input77.test 191923103980 cell440b4 targets440 = true := by
  decide +kernel

theorem test78 : input78.test 230505801633 cell440b4 targets440 = true := by
  decide +kernel

theorem test79 : input79.test 257056060537 cell440b4 targets440 = true := by
  decide +kernel

end Lieb.Tableau.Machine
