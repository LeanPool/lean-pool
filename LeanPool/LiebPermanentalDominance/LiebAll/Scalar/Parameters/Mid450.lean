/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid450Flat
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid450Curve

/-! # The mid response bound at frame cap 450/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem mid450_row :
    RowTest (450/100) (11/100) (67/100) (60/100) (12/100) (25/1000) := by
  have h := row_test (c := mid450) (by norm_num [Valid, mid450, Frac.val_mk])
    (by norm_num [mid450, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [mid450, coord, K, Frac.val_mk]) mid450_flat mid450_curve
  norm_num [mid450, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
