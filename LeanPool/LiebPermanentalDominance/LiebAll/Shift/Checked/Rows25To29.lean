/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 25 through 29 -/

public section

namespace Lieb.Shift

theorem pass25 : (row 25).pass = true := by decide +kernel
theorem pass26 : (row 26).pass = true := by decide +kernel
theorem pass27 : (row 27).pass = true := by decide +kernel
theorem pass28 : (row 28).pass = true := by decide +kernel
theorem pass29 : (row 29).pass = true := by decide +kernel

end Lieb.Shift
