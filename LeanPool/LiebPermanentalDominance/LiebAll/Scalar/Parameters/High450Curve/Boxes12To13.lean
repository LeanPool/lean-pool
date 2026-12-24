/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 12 through 13 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high450_curve_box_12 :
    high450.cover false 14 1048576000 1101004800 7313817600 7549747200 = true := by
  decide +kernel

theorem high450_curve_box_13 :
    high450.cover false 14 1101004800 1153433600 7313817600 7549747200 = true := by
  decide +kernel

end Lieb.Scalar.Data
