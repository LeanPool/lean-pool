/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 16 through 17 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_16 :
    mid375.cover false 13 1074790400 1101004800 6121062400 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_17 :
    mid375.cover false 14 1101004800 1153433600 5950668800 6121062400 = true := by
  decide +kernel

end Lieb.Scalar.Data
