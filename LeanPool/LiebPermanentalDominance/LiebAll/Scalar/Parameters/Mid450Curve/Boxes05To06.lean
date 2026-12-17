/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 5 through 6 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid450_curve_box_5 :
    mid450.cover false 18 838860800 1048576000 6606028800 7549747200 = true := by
  decide +kernel

theorem mid450_curve_box_6 :
    mid450.cover false 17 1048576000 1258291200 6606028800 7077888000 = true := by
  decide +kernel

end Lieb.Scalar.Data
