/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.General
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.LargeInputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeSelection
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 101 through 105 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test101 : input101.generalTest cell575 targets575 = true := by
  decide +kernel

theorem test102 : input102.generalTest cell675 targets675 = true := by
  decide +kernel

theorem test103 : input103.generalTest cell728 targets728 = true := by
  decide +kernel

theorem test104 : input104.generalTest cell850 targets850 = true := by
  decide +kernel

theorem test105 : input105.generalTest cell960 targets960 = true := by
  decide +kernel

end Lieb.Tableau.Machine
