/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders400
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck12
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 70 through 74 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test70 : input70.test 204955774086 cell400b7 targets400 = true := by
  decide +kernel

theorem test71 : input71.test 249808109545 cell400b7 targets400 = true := by
  decide +kernel

theorem test72 : input72.test 267991907988 cell400b7 targets400 = true := by
  decide +kernel

theorem test73 : input73.test 399431277379 cell400b7 targets400 = true := by
  decide +kernel

theorem test74 : input74.test 408036558033 cell400b7 targets400 = true := by
  decide +kernel

end Lieb.Tableau.Machine
