/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShapeProduct

/-!
# Scaling the three character growth bounds

Separating out the term proportional to the number of pairs across the cut makes
each alternative monotone in the exposed fraction. The remaining constant in the
third alternative is nonnegative by the full-star variance inequality.
-/

public section

namespace Lieb.Tableau

variable {n k : ℕ}

/-- Upper bound on the increment divided by the previous moment. The arguments
are a scaled squared content cap, the residual constant and the exposed fraction. -/
@[expose] noncomputable def growthRate (A c x : ℝ) : ℝ :=
  min (x * A / (1 - x) ^ 2) (min ((x + A) / (1 - x))
    (c / (1 - x) ^ 2 + 4 * x / (3 * (1 - x))))

theorem growthRate_nonneg {A c x : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hx : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ growthRate A c x := by
  have h : 0 < 1 - x := sub_pos.mpr hx1
  unfold growthRate
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

theorem growthRate_mono {A c d x y : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    growthRate A c x ≤ growthRate A d y := by
  have h : 0 < 1 - y := sub_pos.mpr hy
  have hy0 := hx.trans hxy
  have hd := hc.trans hcd
  unfold growthRate
  gcongr

/-- Constant left after separating the cross-pair term from the shape bound. -/
@[expose] noncomputable def shapeConstant (p : Nat.Partition n) (k : ℕ) : ℝ :=
  contentSq p / (n : ℝ) ^ 2 - 1 / 6 + 1 / (6 * n) -
    4 * ((contentSum p : ℝ) ^ 2 / (n : ℝ) ^ 3) / (7 - 4 * (k / (n : ℝ)))

theorem shapeConstant_nonneg (p : Nat.Partition n) (hk : k < n) : 0 ≤ shapeConstant p k := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hk' : (k : ℝ) / n < 1 := (div_lt_one hn).2 (Nat.cast_lt.2 hk)
  have hd : (3 : ℝ) ≤ 7 - 4 * (k / (n : ℝ)) := by linarith only [hk']
  rw [shapeConstant, sub_nonneg]
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 3) hd).trans ?_
  have hl := contentSq_lower p
  field_simp at hl ⊢
  linarith only [hl]

private theorem scale_shape_term (p : Nat.Partition n) (hk : k < n) :
    shapeBound p k / ((n : ℝ) - k) ^ 2 =
      shapeConstant p k / (1 - k / (n : ℝ)) ^ 2 +
        4 * (k / (n : ℝ)) / (3 * (1 - k / (n : ℝ))) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hkn : 0 < (n : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 hk)
  have hs : (7 : ℝ) - 4 * (k / (n : ℝ)) = (7 * n - 4 * k) / n := by field_simp
  have hx : (1 : ℝ) - k / (n : ℝ) = ((n : ℝ) - k) / n := by field_simp
  rw [shapeBound, shapeConstant, hs, hx]
  have hd : 0 < (7 : ℝ) * n - 4 * k := by linarith only [hn, hkn]
  field_simp
  ring

theorem crossBound_scaled (p : Nat.Partition n) (hk : k < n) (A : ℝ) :
    crossBound p (A * n) k / ((n - k : ℕ) : ℝ) ^ 2 =
      growthRate A (shapeConstant p k) (k / (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hkn : 0 < (n : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 hk)
  have hx : (1 : ℝ) - k / (n : ℝ) = ((n : ℝ) - k) / n := by field_simp
  rw [crossBound, Nat.cast_sub hk.le, ← min_div_div_right (sq_nonneg _),
    ← min_div_div_right (sq_nonneg _), scale_shape_term p hk, growthRate, hx]
  congr 1
  · field_simp
  congr 1
  field_simp

/-- A single normalized step, valid up to the last box. -/
theorem moment_succ_le_scaled (p : Nat.Partition n) (hk : k < n)
    {A : ℝ} (hA : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n) :
    moment p hk ≤ (1 + growthRate A (shapeConstant p k) (k / (n : ℝ))) * moment p hk.le := by
  rw [← crossBound_scaled p hk]
  exact moment_succ_le_shape p hk hA

end Lieb.Tableau
