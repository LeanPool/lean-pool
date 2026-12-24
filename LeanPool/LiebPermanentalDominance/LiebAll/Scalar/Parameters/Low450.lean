/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Low450Flat
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Low450Curve

/-! # The low response bound at frame cap 450/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem low450_row :
    RowTest (450/100) (11/100) (67/100) (55/100) (10/100) (17/1000) := by
  have h := row_test (c := low450) (by norm_num [Valid, low450, Frac.val_mk])
    (by norm_num [low450, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [low450, coord, K, Frac.val_mk]) low450_flat low450_curve
  norm_num [low450, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
