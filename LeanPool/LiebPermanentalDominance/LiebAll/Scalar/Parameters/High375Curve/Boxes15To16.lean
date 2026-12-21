/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 15 through 16 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high375_curve_box_15 :
    high375.cover false 19 1258291200 1468006400 4928307200 6291456000 = true := by
  decide +kernel

theorem high375_curve_box_16 :
    high375.cover false 19 1468006400 1677721600 4928307200 6291456000 = true := by
  decide +kernel

end Lieb.Scalar.Data
