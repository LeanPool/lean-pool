/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Flat
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Curve

/-! # The high response bound at frame cap 375/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem high375_row :
    RowTest (375/100) (14/100) (59/100) (90/100) (14/100) (52/1000) := by
  have h := row_test (c := high375) (by norm_num [Valid, high375, Frac.val_mk])
    (by norm_num [high375, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [high375, coord, K, Frac.val_mk]) high375_flat high375_curve
  norm_num [high375, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
