/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck16
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 90 through 94 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test90 : input90.test 544606472834 cell484b5 targets528 = true := by
  decide +kernel

theorem test91 : input91.test 646147832711 cell484b7 targets528 = true := by
  decide +kernel

theorem test92 : input92.test 206782656396 cell484b7 targets528 = true := by
  decide +kernel

theorem test93 : input93.test 211802391731 cell528b5 targets528 = true := by
  decide +kernel

theorem test94 : input94.test 227071724576 cell528b5 targets528 = true := by
  decide +kernel

end Lieb.Tableau.Machine
