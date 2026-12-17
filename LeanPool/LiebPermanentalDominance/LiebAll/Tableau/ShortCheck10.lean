/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders323
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck08
import all Mathlib.Data.List.Sort

/-! # Signed character tests for intervals 50 through 54 -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

-- Release the previous kernel check before starting the next interval.
set_option Elab.async false

theorem test50 : input50.test 225882896707 cell288b4 targets323 = true := by
  decide +kernel

theorem test51 : input51.test 245518235424 cell288b4 targets323 = true := by
  decide +kernel

theorem test52 : input52.test 251498088160 cell288b6 targets323 = true := by
  decide +kernel

theorem test53 : input53.test 293261008345 cell288b6 targets323 = true := by
  decide +kernel

theorem test54 : input54.test 202468186450 cell323b4 targets323 = true := by
  decide +kernel

end Lieb.Tableau.Machine
