/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell

/-! # Breaking large support scans into intervals -/

public section

namespace LiebAll.Cycles.Bands.Cell

/-- Checks that the cell's bound meets the target at a single support size. -/
@[expose] def covers (d : Cell) (t : Targets) (l : ℕ) : Bool :=
  let b := d.bound l
  let e := t.cost l
  decide (b.1 * 10^e.2 ≤ e.1 * b.2)

/-- Checks support coverage over consecutive sizes starting at lo. -/
@[expose] def window (d : Cell) (t : Targets) (lo count : ℕ) : Bool :=
  (List.range count).all fun i => d.covers t (lo+i)

theorem window_sound {d : Cell} {t : Targets} {lo count l : ℕ}
    (ht : d.window t lo count = true) (hl : lo ≤ l) (hu : l < lo + count) :
    d.covers t l = true := by
  have h := List.all_eq_true.mp ht (l-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using h

theorem window_append {d : Cell} {t : Targets} {lo m n : ℕ}
    (left : d.window t lo m = true) (right : d.window t (lo + m) n = true) :
    d.window t lo (m + n) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases hm : i < m
  · exact window_sound left (by omega) (by omega)
  · exact window_sound right (by omega) (by omega)

private theorem scan_of_covers {d : Cell} {t : Targets} {j : ℕ}
    (ht : ∀ l, 21 ≤ l → l ≤ j + 20 → d.covers t l = true) :
    d.scan t j = true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨ih (fun l hl hu => ht l hl (by omega)),ht (j+21) (by omega) (by omega)⟩

theorem check_of_covers {d : Cell} {t : Targets}
    (hz : d.Z * d.hi < scale * 2 ^ 30) (hh : 20 ≤ d.hi)
    (ht : ∀ l, 21 ≤ l → l ≤ d.hi → d.covers t l = true) :
    d.check t = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hz,scan_of_covers ?_⟩
  rwa [Nat.sub_add_cancel hh]

theorem check_of_window {d : Cell} {t : Targets}
    (hz : d.Z * d.hi < scale * 2 ^ 30) (hh : 20 ≤ d.hi)
    (checked : d.window t 21 (d.hi - 20) = true) : d.check t = true := by
  apply check_of_covers hz hh
  intro l hl hu
  exact window_sound checked hl (by omega)

end LiebAll.Cycles.Bands.Cell
