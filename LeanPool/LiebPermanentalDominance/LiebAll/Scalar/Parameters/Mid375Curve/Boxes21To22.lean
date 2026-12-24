/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 21 through 22 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_21 :
    mid375.cover false 15 1153433600 1205862400 5950668800 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_22 :
    mid375.cover false 15 1205862400 1258291200 5950668800 6291456000 = true := by
  decide +kernel

end Lieb.Scalar.Data
