/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 12 through 15 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_12 :
    mid375.cover false 16 1048576000 1153433600 5609881600 5950668800 = true := by
  decide +kernel

theorem mid375_curve_box_13 :
    mid375.cover false 14 1048576000 1101004800 5950668800 6121062400 = true := by
  decide +kernel

theorem mid375_curve_box_14 :
    mid375.cover false 12 1048576000 1074790400 6121062400 6206259200 = true := by
  decide +kernel

theorem mid375_curve_box_15 :
    mid375.cover false 12 1048576000 1074790400 6206259200 6291456000 = true := by
  decide +kernel

end Lieb.Scalar.Data
