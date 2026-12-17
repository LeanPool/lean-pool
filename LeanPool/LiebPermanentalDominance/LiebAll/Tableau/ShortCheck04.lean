/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck02
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 20 through 24 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test20 : input20.test 201012755427 cell211h14 targets219 = true := by
  decide +kernel

theorem test21 : input21.test 187671733439 cell219h12 targets219 = true := by
  decide +kernel

theorem test22 : input22.test 213176160132 cell219h13 targets219 = true := by
  decide +kernel

theorem test23 : input23.test 229540012030 cell219h14 targets219 = true := by
  decide +kernel

theorem test24 : input24.test 184129610108 cell229b7 targets271 = true := by
  decide +kernel

end Lieb.Tableau.Machine
