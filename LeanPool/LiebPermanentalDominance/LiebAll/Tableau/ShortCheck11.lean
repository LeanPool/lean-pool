/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders323
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck13
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 55 through 59 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test55 : input55.test 218011032884 cell323b4 targets323 = true := by
  decide +kernel

theorem test56 : input56.test 241113620345 cell323b4 targets323 = true := by
  decide +kernel

theorem test57 : input57.test 250118826558 cell323b4 targets323 = true := by
  decide +kernel

theorem test58 : input58.test 279808252224 cell323b7 targets323 = true := by
  decide +kernel

theorem test59 : input59.test 386271335681 cell323b7 targets323 = true := by
  decide +kernel

end Lieb.Tableau.Machine
