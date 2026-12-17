/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck21
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 95 through 99 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test95 : input95.test 275294824151 cell528b5 targets528 = true := by
  decide +kernel

theorem test96 : input96.test 323255425822 cell528b5 targets528 = true := by
  decide +kernel

theorem test97 : input97.test 517890001834 cell528b5 targets528 = true := by
  decide +kernel

theorem test98 : input98.test 708967857096 cell528b5 targets528 = true := by
  decide +kernel

theorem test99 : input99.test 637882227084 cell528b7 targets528 = true := by
  decide +kernel

end Lieb.Tableau.Machine
