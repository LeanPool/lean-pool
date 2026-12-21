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

theorem high450_curve_box_1 :
    high450.cover false 23 0 1677721600 0 3774873600 = true := by
  decide +kernel

theorem high450_curve_box_2 :
    high450.cover false 22 0 838860800 3774873600 7549747200 = true := by
  decide +kernel

theorem high450_curve_box_3 :
    high450.cover false 21 838860800 1677721600 3774873600 5662310400 = true := by
  decide +kernel

theorem high450_curve_box_4 :
    high450.cover false 19 838860800 1258291200 5662310400 6606028800 = true := by
  decide +kernel

end Lieb.Scalar.Data
