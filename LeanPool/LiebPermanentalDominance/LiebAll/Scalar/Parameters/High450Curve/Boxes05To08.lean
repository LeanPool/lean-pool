/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 5 through 8 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high450_curve_box_5 :
    high450.cover false 17 838860800 1048576000 6606028800 7077888000 = true := by
  decide +kernel

theorem high450_curve_box_6 :
    high450.cover false 16 838860800 943718400 7077888000 7549747200 = true := by
  decide +kernel

theorem high450_curve_box_7 :
    high450.cover false 15 943718400 1048576000 7077888000 7313817600 = true := by
  decide +kernel

theorem high450_curve_box_8 :
    high450.cover false 14 943718400 996147200 7313817600 7549747200 = true := by
  decide +kernel

end Lieb.Scalar.Data
