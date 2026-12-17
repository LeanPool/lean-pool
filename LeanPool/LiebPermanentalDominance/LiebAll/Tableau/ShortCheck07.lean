/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck09
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 35 through 39 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test35 : input35.test 208335480987 cell242b7 targets271 = true := by
  decide +kernel

theorem test36 : input36.test 200127351209 cell242b7 targets271 = true := by
  decide +kernel

theorem test37 : input37.test 190476202027 cell255b6 targets271 = true := by
  decide +kernel

theorem test38 : input38.test 194489737856 cell255b6 targets271 = true := by
  decide +kernel

theorem test39 : input39.test 221070249286 cell255b6 targets271 = true := by
  decide +kernel

end Lieb.Tableau.Machine
