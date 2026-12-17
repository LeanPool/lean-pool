/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 9 through 11 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high450_curve_box_9 :
    high450.cover false 14 996147200 1048576000 7313817600 7549747200 = true := by
  decide +kernel

theorem high450_curve_box_10 :
    high450.cover false 17 1048576000 1258291200 6606028800 7077888000 = true := by
  decide +kernel

theorem high450_curve_box_11 :
    high450.cover false 15 1048576000 1153433600 7077888000 7313817600 = true := by
  decide +kernel

end Lieb.Scalar.Data
