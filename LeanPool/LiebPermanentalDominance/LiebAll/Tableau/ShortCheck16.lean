/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders440
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck14
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 80 through 84 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test80 : input80.test 323090009029 cell440b4 targets440 = true := by
  decide +kernel

theorem test81 : input81.test 396686435528 cell440b4 targets440 = true := by
  decide +kernel

theorem test82 : input82.test 514597050021 cell440b7 targets440 = true := by
  decide +kernel

theorem test83 : input83.test 423053573673 cell440b7 targets440 = true := by
  decide +kernel

theorem test84 : input84.test 210936874670 cell440b7 targets440 = true := by
  decide +kernel

end Lieb.Tableau.Machine
