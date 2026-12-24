/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 8 through 11 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high375_curve_box_8 :
    high375.cover false 15 996147200 1048576000 5950668800 6291456000 = true := by
  decide +kernel

theorem high375_curve_box_9 :
    high375.cover false 18 1048576000 1258291200 4928307200 5609881600 = true := by
  decide +kernel

theorem high375_curve_box_10 :
    high375.cover false 16 1048576000 1153433600 5609881600 5950668800 = true := by
  decide +kernel

theorem high375_curve_box_11 :
    high375.cover false 15 1048576000 1101004800 5950668800 6291456000 = true := by
  decide +kernel

end Lieb.Scalar.Data
