/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 20 through 24 -/

public section

namespace Lieb.Shift

theorem pass20 : (row 20).pass = true := by decide +kernel
theorem pass21 : (row 21).pass = true := by decide +kernel
theorem pass22 : (row 22).pass = true := by decide +kernel
theorem pass23 : (row 23).pass = true := by decide +kernel
theorem pass24 : (row 24).pass = true := by decide +kernel

end Lieb.Shift
