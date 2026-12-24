/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 1 through 4 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high375_curve_box_1 :
    high375.cover false 23 0 838860800 0 6291456000 = true := by
  decide +kernel

theorem high375_curve_box_2 :
    high375.cover false 22 838860800 1677721600 838860800 3565158400 = true := by
  decide +kernel

theorem high375_curve_box_3 :
    high375.cover false 20 838860800 1258291200 3565158400 4928307200 = true := by
  decide +kernel

theorem high375_curve_box_4 :
    high375.cover false 18 838860800 1048576000 4928307200 5609881600 = true := by
  decide +kernel

end Lieb.Scalar.Data
