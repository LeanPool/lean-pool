/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Cover

/-! # Combining the checked children of a subdivided box -/

public section

namespace Lieb.Scalar.Data

theorem cover_of_left_right (c : Data) (flat : Bool) (fuel lo hi bot top : ℕ) :
    let lower := max bot (if flat then K else lo)
    let midpoint := (lo + hi) / 2
    top - lower ≤ 4 * (hi - lo) →
    c.cover flat fuel lo midpoint lower top = true →
    c.cover flat fuel midpoint hi lower top = true →
    c.cover flat (fuel + 1) lo hi bot top = true := by
  intro lower midpoint hsplit hleft hright
  rw [cover]
  dsimp only
  by_cases hempty : top < lower
  · rw [ite_eq_left hempty]
  rw [ite_eq_right hempty]
  by_cases hbox : c.box flat lo hi lower top = true
  · rw [ite_eq_left hbox]
  rw [ite_eq_right hbox, ite_eq_left hsplit, Bool.and_eq_true]
  exact ⟨hleft, hright⟩

theorem cover_of_lower_upper (c : Data) (flat : Bool) (fuel lo hi bot top : ℕ) :
    let lower := max bot (if flat then K else lo)
    let midpoint := (lower + top) / 2
    ¬ top - lower ≤ 4 * (hi - lo) →
    c.cover flat fuel lo hi lower midpoint = true →
    c.cover flat fuel lo hi midpoint top = true →
    c.cover flat (fuel + 1) lo hi bot top = true := by
  intro lower midpoint hsplit hleft hright
  rw [cover]
  dsimp only
  by_cases hempty : top < lower
  · rw [ite_eq_left hempty]
  rw [ite_eq_right hempty]
  by_cases hbox : c.box flat lo hi lower top = true
  · rw [ite_eq_left hbox]
  rw [ite_eq_right hbox, ite_eq_right hsplit, Bool.and_eq_true]
  exact ⟨hleft, hright⟩

end Lieb.Scalar.Data
