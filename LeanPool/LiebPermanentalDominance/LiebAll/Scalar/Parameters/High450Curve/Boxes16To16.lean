/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve boxes 16 through 16 for the high response -/

public section

namespace Lieb.Scalar.Data

theorem high450_curve_box_16 :
    high450.cover false 19 1258291200 1677721600 6606028800 7549747200 = true := by
  decide +kernel

end Lieb.Scalar.Data
