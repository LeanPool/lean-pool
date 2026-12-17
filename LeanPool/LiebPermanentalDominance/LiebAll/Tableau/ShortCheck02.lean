/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck00
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 10 through 14 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test10 : input10.test 182666040960 cell179h13 targets203 = true := by
  decide +kernel

theorem test11 : input11.test 182174495019 cell187h12 targets203 = true := by
  decide +kernel

theorem test12 : input12.test 220811866585 cell187h13 targets203 = true := by
  decide +kernel

theorem test13 : input13.test 199398654901 cell195h12 targets203 = true := by
  decide +kernel

theorem test14 : input14.test 216966326867 cell195h13 targets203 = true := by
  decide +kernel

end Lieb.Tableau.Machine
