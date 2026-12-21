/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 12 through 14 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high375_curve_box_12 :
    high375.cover false 15 1101004800 1153433600 5950668800 6291456000 = true := by
  decide +kernel

theorem high375_curve_box_13 :
    high375.cover false 17 1153433600 1258291200 5609881600 6291456000 = true := by
  decide +kernel

theorem high375_curve_box_14 :
    high375.cover false 20 1258291200 1677721600 3565158400 4928307200 = true := by
  decide +kernel

end Lieb.Scalar.Data
