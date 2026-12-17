/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 9 through 11 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_9 :
    mid375.cover false 13 996147200 1022361600 6121062400 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_10 :
    mid375.cover false 13 1022361600 1048576000 6121062400 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_11 :
    mid375.cover false 18 1048576000 1258291200 4928307200 5609881600 = true := by
  decide +kernel

end Lieb.Scalar.Data
