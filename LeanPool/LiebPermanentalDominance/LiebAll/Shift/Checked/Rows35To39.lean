/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 35 through 39 -/

public section

namespace Lieb.Shift

theorem pass35 : (row 35).pass = true := by decide +kernel
theorem pass36 : (row 36).pass = true := by decide +kernel
theorem pass37 : (row 37).pass = true := by decide +kernel
theorem pass38 : (row 38).pass = true := by decide +kernel
theorem pass39 : (row 39).pass = true := by decide +kernel

end Lieb.Shift
