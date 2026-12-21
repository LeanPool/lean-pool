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

/-! # Signed character certificate at order 850 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

theorem test104 : input104.generalTest cell850 targets850 = true := by
  decide +kernel

end Lieb.Tableau.Machine
