/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 15 through 19 -/

public section

namespace Lieb.Shift

theorem pass15 : (row 15).pass = true := by decide +kernel
theorem pass16 : (row 16).pass = true := by decide +kernel
theorem pass17 : (row 17).pass = true := by decide +kernel
theorem pass18 : (row 18).pass = true := by decide +kernel
theorem pass19 : (row 19).pass = true := by decide +kernel

end Lieb.Shift
