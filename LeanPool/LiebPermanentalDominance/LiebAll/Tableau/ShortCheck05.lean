/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck07
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 25 through 29 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test25 : input25.test 201829507899 cell229b7 targets271 = true := by
  decide +kernel

theorem test26 : input26.test 207440248160 cell229b7 targets271 = true := by
  decide +kernel

theorem test27 : input27.test 221345029227 cell229b7 targets271 = true := by
  decide +kernel

theorem test28 : input28.test 223050927368 cell229b7 targets271 = true := by
  decide +kernel

theorem test29 : input29.test 172388985499 cell229b7 targets271 = true := by
  decide +kernel

end Lieb.Tableau.Machine
