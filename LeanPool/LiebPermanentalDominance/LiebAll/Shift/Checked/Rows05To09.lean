/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Radial correction checks for rows 5 through 9 -/

public section

namespace Lieb.Shift

theorem pass5 : (row 5).pass = true := by decide +kernel
theorem pass6 : (row 6).pass = true := by decide +kernel
theorem pass7 : (row 7).pass = true := by decide +kernel
theorem pass8 : (row 8).pass = true := by decide +kernel
theorem pass9 : (row 9).pass = true := by decide +kernel

end Lieb.Shift
