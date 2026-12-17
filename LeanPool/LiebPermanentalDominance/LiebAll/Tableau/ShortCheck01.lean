/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck03
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 5 through 9 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test5 : input5.test 185957747562 cell155h12 targets171 = true := by
  decide +kernel

theorem test6 : input6.test 193948333253 cell163h12 targets171 = true := by
  decide +kernel

theorem test7 : input7.test 191216890688 cell171h12 targets171 = true := by
  decide +kernel

theorem test8 : input8.test 154260440678 cell171h13 targets171 = true := by
  decide +kernel

theorem test9 : input9.test 186361194108 cell179h12 targets203 = true := by
  decide +kernel

end Lieb.Tableau.Machine
