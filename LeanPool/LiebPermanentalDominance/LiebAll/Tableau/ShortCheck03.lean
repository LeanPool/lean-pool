/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck05
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 15 through 19 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test15 : input15.test 196220751007 cell203h12 targets203 = true := by
  decide +kernel

theorem test16 : input16.test 210145818146 cell203h13 targets203 = true := by
  decide +kernel

theorem test17 : input17.test 165872925669 cell203h14 targets203 = true := by
  decide +kernel

theorem test18 : input18.test 191670340398 cell211h12 targets219 = true := by
  decide +kernel

theorem test19 : input19.test 213950730877 cell211h13 targets219 = true := by
  decide +kernel

end Lieb.Tableau.Machine
