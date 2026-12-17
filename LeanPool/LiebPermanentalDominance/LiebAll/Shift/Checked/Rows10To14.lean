/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 10 through 14 -/

public section

namespace Lieb.Shift

theorem pass10 : (row 10).pass = true := by decide +kernel
theorem pass11 : (row 11).pass = true := by decide +kernel
theorem pass12 : (row 12).pass = true := by decide +kernel
theorem pass13 : (row 13).pass = true := by decide +kernel
theorem pass14 : (row 14).pass = true := by decide +kernel

end Lieb.Shift
