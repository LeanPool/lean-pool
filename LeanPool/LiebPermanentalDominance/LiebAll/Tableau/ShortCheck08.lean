/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck06
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 40 through 44 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test40 : input40.test 272333719759 cell255b6 targets271 = true := by
  decide +kernel

theorem test41 : input41.test 283142005344 cell255b6 targets271 = true := by
  decide +kernel

theorem test42 : input42.test 188838943638 cell271b7 targets271 = true := by
  decide +kernel

theorem test43 : input43.test 206284718990 cell271b7 targets271 = true := by
  decide +kernel

theorem test44 : input44.test 212104004197 cell271b7 targets271 = true := by
  decide +kernel

end Lieb.Tableau.Machine
