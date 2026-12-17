/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck19
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 85 through 89 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test85 : input85.test 211104980649 cell484b5 targets528 = true := by
  decide +kernel

theorem test86 : input86.test 230989856107 cell484b5 targets528 = true := by
  decide +kernel

theorem test87 : input87.test 277672966401 cell484b5 targets528 = true := by
  decide +kernel

theorem test88 : input88.test 320354747588 cell484b5 targets528 = true := by
  decide +kernel

theorem test89 : input89.test 398634419470 cell484b5 targets528 = true := by
  decide +kernel

end Lieb.Tableau.Machine
