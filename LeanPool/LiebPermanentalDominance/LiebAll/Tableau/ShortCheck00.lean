/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 0 through 4 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test0 : input0.test 148923793491 cell144h12 targets171 = true := by
  decide +kernel

theorem test1 : input1.test 154440692142 cell145h12 targets171 = true := by
  decide +kernel

theorem test2 : input2.test 154185364146 cell146h12 targets171 = true := by
  decide +kernel

theorem test3 : input3.test 153934434059 cell147h12 targets171 = true := by
  decide +kernel

theorem test4 : input4.test 167743264557 cell151h12 targets171 = true := by
  decide +kernel

end Lieb.Tableau.Machine
