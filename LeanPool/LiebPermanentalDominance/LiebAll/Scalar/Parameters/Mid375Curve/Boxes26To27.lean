/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 26 through 27 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_26 :
    mid375.cover false 17 1363148800 1468006400 5609881600 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_27 :
    mid375.cover false 19 1468006400 1677721600 4928307200 6291456000 = true := by
  decide +kernel

end Lieb.Scalar.Data
