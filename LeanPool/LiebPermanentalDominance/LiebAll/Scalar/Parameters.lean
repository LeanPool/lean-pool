/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Cover

/-! # The three covariance inequalities at each of the two required frame caps

Each check covers both branches of the response curve. Run checks
serially so that the memory for one subdivision can be released before
the next one begins.
-/

public section
namespace Lieb.Scalar.Data
open Lieb.Frame

set_option Elab.async false

@[expose] def low375 : Data :=
  ⟨⟨375,100,by decide⟩,⟨14,100,by decide⟩,⟨59,100,by decide⟩,
    ⟨55,100,by decide⟩,⟨10,100,by decide⟩,⟨17,1000,by decide⟩⟩

theorem low375_flat : low375.cover true 24 0 (K*14/100) K (K*375/100) = true := by
  decide +kernel

theorem low375_curve : low375.cover false 24 0 K 0 (K*375/100) = true := by
  decide +kernel

theorem low375_row :
    RowTest (375/100) (14/100) (59/100) (55/100) (10/100) (17/1000) := by
  have h := row_test (c := low375) (by norm_num [Valid, low375, Frac.val_mk])
    (by norm_num [low375, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [low375, coord, K, Frac.val_mk]) low375_flat low375_curve
  norm_num [low375, Frac.val_mk] at h ⊢
  exact h

@[expose] def mid375 : Data :=
  ⟨⟨375,100,by decide⟩,⟨14,100,by decide⟩,⟨59,100,by decide⟩,
    ⟨60,100,by decide⟩,⟨12,100,by decide⟩,⟨25,1000,by decide⟩⟩

theorem mid375_flat : mid375.cover true 24 0 (K*14/100) K (K*375/100) = true := by
  decide +kernel

theorem mid375_curve : mid375.cover false 24 0 K 0 (K*375/100) = true := by
  decide +kernel

theorem mid375_row :
    RowTest (375/100) (14/100) (59/100) (60/100) (12/100) (25/1000) := by
  have h := row_test (c := mid375) (by norm_num [Valid, mid375, Frac.val_mk])
    (by norm_num [mid375, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [mid375, coord, K, Frac.val_mk]) mid375_flat mid375_curve
  norm_num [mid375, Frac.val_mk] at h ⊢
  exact h

@[expose] def high375 : Data :=
  ⟨⟨375,100,by decide⟩,⟨14,100,by decide⟩,⟨59,100,by decide⟩,
    ⟨90,100,by decide⟩,⟨14,100,by decide⟩,⟨52,1000,by decide⟩⟩

theorem high375_flat : high375.cover true 24 0 (K*14/100) K (K*375/100) = true := by
  decide +kernel

theorem high375_curve : high375.cover false 24 0 K 0 (K*375/100) = true := by
  decide +kernel

theorem high375_row :
    RowTest (375/100) (14/100) (59/100) (90/100) (14/100) (52/1000) := by
  have h := row_test (c := high375) (by norm_num [Valid, high375, Frac.val_mk])
    (by norm_num [high375, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [high375, coord, K, Frac.val_mk]) high375_flat high375_curve
  norm_num [high375, Frac.val_mk] at h ⊢
  exact h

@[expose] def low450 : Data :=
  ⟨⟨450,100,by decide⟩,⟨11,100,by decide⟩,⟨67,100,by decide⟩,
    ⟨55,100,by decide⟩,⟨10,100,by decide⟩,⟨17,1000,by decide⟩⟩

theorem low450_flat : low450.cover true 24 0 (K*11/100) K (K*450/100) = true := by
  decide +kernel

theorem low450_curve : low450.cover false 24 0 K 0 (K*450/100) = true := by
  decide +kernel

theorem low450_row :
    RowTest (450/100) (11/100) (67/100) (55/100) (10/100) (17/1000) := by
  have h := row_test (c := low450) (by norm_num [Valid, low450, Frac.val_mk])
    (by norm_num [low450, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [low450, coord, K, Frac.val_mk]) low450_flat low450_curve
  norm_num [low450, Frac.val_mk] at h ⊢
  exact h

@[expose] def mid450 : Data :=
  ⟨⟨450,100,by decide⟩,⟨11,100,by decide⟩,⟨67,100,by decide⟩,
    ⟨60,100,by decide⟩,⟨12,100,by decide⟩,⟨25,1000,by decide⟩⟩

theorem mid450_flat : mid450.cover true 24 0 (K*11/100) K (K*450/100) = true := by
  decide +kernel

theorem mid450_curve : mid450.cover false 24 0 K 0 (K*450/100) = true := by
  decide +kernel

theorem mid450_row :
    RowTest (450/100) (11/100) (67/100) (60/100) (12/100) (25/1000) := by
  have h := row_test (c := mid450) (by norm_num [Valid, mid450, Frac.val_mk])
    (by norm_num [mid450, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [mid450, coord, K, Frac.val_mk]) mid450_flat mid450_curve
  norm_num [mid450, Frac.val_mk] at h ⊢
  exact h

@[expose] def high450 : Data :=
  ⟨⟨450,100,by decide⟩,⟨11,100,by decide⟩,⟨67,100,by decide⟩,
    ⟨90,100,by decide⟩,⟨14,100,by decide⟩,⟨52,1000,by decide⟩⟩

theorem high450_flat : high450.cover true 24 0 (K*11/100) K (K*450/100) = true := by
  decide +kernel

theorem high450_curve : high450.cover false 24 0 K 0 (K*450/100) = true := by
  decide +kernel

theorem high450_row :
    RowTest (450/100) (11/100) (67/100) (90/100) (14/100) (52/1000) := by
  have h := row_test (c := high450) (by norm_num [Valid, high450, Frac.val_mk])
    (by norm_num [high450, coord, K, Frac.val_mk]) (by decide +kernel)
    (by norm_num [high450, coord, K, Frac.val_mk]) high450_flat high450_curve
  norm_num [high450, Frac.val_mk] at h ⊢
  exact h

end Lieb.Scalar.Data
