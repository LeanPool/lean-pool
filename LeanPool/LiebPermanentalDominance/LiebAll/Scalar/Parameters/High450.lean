/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Flat
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve

/-! # The high response bound at frame cap 450/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem high450_row :
    RowTest (450/100) (11/100) (67/100) (90/100) (14/100) (52/1000) := by
  have h := row_test (c := high450) (by norm_num [Valid, high450, Frac.val_mk])
    (by norm_num [high450, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [high450, coord, K, Frac.val_mk]) high450_flat high450_curve
  norm_num [high450, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
