/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck04
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 30 through 34 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test30 : input30.test 177798027855 cell242b7 targets271 = true := by
  decide +kernel

theorem test31 : input31.test 180231981931 cell242b7 targets271 = true := by
  decide +kernel

theorem test32 : input32.test 201253504473 cell242b7 targets271 = true := by
  decide +kernel

theorem test33 : input33.test 221838557000 cell242b7 targets271 = true := by
  decide +kernel

theorem test34 : input34.test 228468096167 cell242b7 targets271 = true := by
  decide +kernel

end Lieb.Tableau.Machine
