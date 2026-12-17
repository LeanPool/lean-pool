/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 5 through 8 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid375_curve_box_5 :
    mid375.cover false 17 838860800 943718400 5609881600 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_6 :
    mid375.cover false 16 943718400 1048576000 5609881600 5950668800 = true := by
  decide +kernel

theorem mid375_curve_box_7 :
    mid375.cover false 15 943718400 996147200 5950668800 6291456000 = true := by
  decide +kernel

theorem mid375_curve_box_8 :
    mid375.cover false 14 996147200 1048576000 5950668800 6121062400 = true := by
  decide +kernel

end Lieb.Scalar.Data
