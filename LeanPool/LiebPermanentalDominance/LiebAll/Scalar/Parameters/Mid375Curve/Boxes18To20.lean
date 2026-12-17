/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 18 through 20 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_18 :
    mid375.cover false 13 1101004800 1127219200 6121062400 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_19 :
    mid375.cover false 13 1127219200 1153433600 6121062400 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_20 :
    mid375.cover false 16 1153433600 1258291200 5609881600 5950668800 = true := by
  decide +kernel

end Lieb.Scalar.Data
