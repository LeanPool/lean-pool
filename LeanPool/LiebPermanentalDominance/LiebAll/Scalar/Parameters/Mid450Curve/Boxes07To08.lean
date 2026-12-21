/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 7 through 8 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid450_curve_box_7 :
    mid450.cover false 17 1048576000 1258291200 7077888000 7549747200 = true := by
  decide +kernel

theorem mid450_curve_box_8 :
    mid450.cover false 19 1258291200 1677721600 5662310400 6606028800 = true := by
  decide +kernel

end Lieb.Scalar.Data
