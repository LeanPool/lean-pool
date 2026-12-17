/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 9 through 9 for the mid response -/

public section

namespace Lieb.Scalar.Data

theorem mid450_curve_box_9 :
    mid450.cover false 19 1258291200 1677721600 6606028800 7549747200 = true := by
  decide +kernel

end Lieb.Scalar.Data
