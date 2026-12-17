/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders323
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck11
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 45 through 49 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test45 : input45.test 270913157204 cell271b7 targets271 = true := by
  decide +kernel

theorem test46 : input46.test 205745894375 cell271b7 targets271 = true := by
  decide +kernel

theorem test47 : input47.test 207384583390 cell271b7 targets271 = true := by
  decide +kernel

theorem test48 : input48.test 181130985438 cell288b4 targets323 = true := by
  decide +kernel

theorem test49 : input49.test 183040627105 cell288b4 targets323 = true := by
  decide +kernel

end Lieb.Tableau.Machine
