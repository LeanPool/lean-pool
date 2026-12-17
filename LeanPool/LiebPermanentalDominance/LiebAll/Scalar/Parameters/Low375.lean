/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Low375Flat
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Low375Curve

/-! # The low response bound at frame cap 375/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem low375_row :
    RowTest (375/100) (14/100) (59/100) (55/100) (10/100) (17/1000) := by
  have h := row_test (c := low375) (by norm_num [Valid, low375, Frac.val_mk])
    (by norm_num [low375, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [low375, coord, K, Frac.val_mk]) low375_flat low375_curve
  norm_num [low375, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
