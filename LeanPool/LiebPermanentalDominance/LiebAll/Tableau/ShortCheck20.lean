/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck18
import all Mathlib.Data.List.Sort

/-! # Signed character tests for interval 100 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test100 : input100.test 212280565127 cell528b7 targets528 = true := by
  decide +kernel

end Lieb.Tableau.Machine
