/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 0 through 4 -/

public section

namespace Lieb.Shift

theorem pass0 : (row 0).pass = true := by decide +kernel
theorem pass1 : (row 1).pass = true := by decide +kernel
theorem pass2 : (row 2).pass = true := by decide +kernel
theorem pass3 : (row 3).pass = true := by decide +kernel
theorem pass4 : (row 4).pass = true := by decide +kernel

end Lieb.Shift
