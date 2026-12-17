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

/-! # Signed character certificates through order 728 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

theorem test101 : input101.generalTest cell575 targets575 = true := by
  decide +kernel

theorem test102 : input102.generalTest cell675 targets675 = true := by
  decide +kernel

theorem test103 : input103.generalTest cell728 targets728 = true := by
  decide +kernel

end Lieb.Tableau.Machine
