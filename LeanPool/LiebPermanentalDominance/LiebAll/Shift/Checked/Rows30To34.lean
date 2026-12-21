/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 30 through 34 -/

public section

namespace Lieb.Shift

theorem pass30 : (row 30).pass = true := by decide +kernel
theorem pass31 : (row 31).pass = true := by decide +kernel
theorem pass32 : (row 32).pass = true := by decide +kernel
theorem pass33 : (row 33).pass = true := by decide +kernel
theorem pass34 : (row 34).pass = true := by decide +kernel

end Lieb.Shift
