/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Flat
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve

/-! # The mid response bound at frame cap 375/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem mid375_row :
    RowTest (375/100) (14/100) (59/100) (60/100) (12/100) (25/1000) := by
  have h := row_test (c := mid375) (by norm_num [Valid, mid375, Frac.val_mk])
    (by norm_num [mid375, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [mid375, coord, K, Frac.val_mk]) mid375_flat mid375_curve
  norm_num [mid375, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
