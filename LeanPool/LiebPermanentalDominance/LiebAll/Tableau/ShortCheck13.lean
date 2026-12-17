/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders400
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck15
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 65 through 69 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test65 : input65.test 306820411070 cell360b7 targets400 = true := by
  decide +kernel

theorem test66 : input66.test 363354436764 cell360b7 targets400 = true := by
  decide +kernel

theorem test67 : input67.test 398780143955 cell360b7 targets400 = true := by
  decide +kernel

theorem test68 : input68.test 209332805077 cell360b7 targets400 = true := by
  decide +kernel

theorem test69 : input69.test 189353140809 cell400b7 targets400 = true := by
  decide +kernel

end Lieb.Tableau.Machine
