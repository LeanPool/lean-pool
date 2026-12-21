/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 23 through 25 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_23 :
    mid375.cover false 20 1258291200 1677721600 3565158400 4928307200 = true := by
  decide +kernel

theorem mid375_curve_box_24 :
    mid375.cover false 18 1258291200 1468006400 4928307200 5609881600 = true := by
  decide +kernel

theorem mid375_curve_box_25 :
    mid375.cover false 17 1258291200 1363148800 5609881600 6291456000 = true := by
  decide +kernel

end Lieb.Scalar.Data
