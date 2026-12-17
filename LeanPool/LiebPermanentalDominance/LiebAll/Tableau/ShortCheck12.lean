/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders323
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders400
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck10
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 60 through 64 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test60 : input60.test 202775265336 cell323b7 targets323 = true := by
  decide +kernel

theorem test61 : input61.test 190223224185 cell360b7 targets400 = true := by
  decide +kernel

theorem test62 : input62.test 202053961211 cell360b7 targets400 = true := by
  decide +kernel

theorem test63 : input63.test 220999213666 cell360b7 targets400 = true := by
  decide +kernel

theorem test64 : input64.test 244651941550 cell360b7 targets400 = true := by
  decide +kernel

end Lieb.Tableau.Machine
