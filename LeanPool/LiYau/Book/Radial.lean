/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Time

/-! # Spatial Lipschitz bounds and compact superlevel sets -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

/-- The maximum value of the time-t Euclidean Gaussian on a page. -/
def peak (d : ℕ) (t : ℝ) := (4*π*t)^(-(dim d)/2)

theorem peak_bound (d : ℕ) (h : 0 < t) (b : 0 ≤ D) : gaussian d t D ≤ peak d t := by
  unfold peak gaussian
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem linear_moment (d : ℕ) (h : 0 < t) (r : ℝ) :
    |r| * gaussian d t (r^2) ≤ (8*t*scaleCost d 2) * gaussian d (2*t) (r^2) +
      gaussian d t (r^2) := by
  have a : |r| ≤ r^2+1 := by nlinarith [sq_abs r,sq_nonneg (|r|-1)]
  apply (mul_le_mul_of_nonneg_right a (gauss_pos d h _).le).trans
  rw [add_mul,one_mul]
  exact add_le_add_left (displacement d h _) _

theorem radial_lip (d : ℕ) (h : 0 < t) :
    ∃ K, LipschitzWith K (fun r : ℝ => gaussian d t (r^2)) := by
  let A := (8*t*scaleCost d 2) * peak d (2*t) + peak d t
  have a : 0 ≤ A := by unfold A scaleCost peak; positivity
  have e (r : ℝ) : HasDerivAt (fun s => gaussian d t (s^2))
      (-(r * gaussian d t (r^2)) / (2*t)) r := by
    refine ((((hasDerivAt_id' r).pow 2).neg.div_const (4*t)).exp.const_mul
      ((4*π*t)^(-(dim d)/2))).congr_deriv ?_
    unfold gaussian
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  refine ⟨⟨A/(2*t),by positivity⟩,lipschitzWith_of_nnNorm_deriv_le
    (fun r => (e r).differentiableAt) (fun r => ?_)⟩
  change ‖deriv _ r‖ ≤ A/(2*t)
  rw [(e r).deriv,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos (gauss_pos d h _),
    abs_of_pos (by positivity : 0 < 2*t)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (linear_moment d h r).trans (add_le_add
    (mul_le_mul_of_nonneg_left (peak_bound d (by positivity) (sq_nonneg _))
      (by unfold scaleCost; positivity)) (peak_bound d h (sq_nonneg _)))

theorem row_lip (h : 0 < t) (x : Point N d) : ∃ K, LipschitzWith K (heat t x) := by
  obtain ⟨K,c⟩ := radial_lip d h
  have b := c.comp ((LipschitzWith.dist_left (mirror x.flat)).comp (flat_lip (N := N)))
  exact ⟨_,(c.comp (LipschitzWith.dist_left x)).sub
    (((reflect N) • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp b)⟩

theorem row_compact (p : 2 ≤ N) (h : 0 < t) (x : Point N d) (i : 0 < r) :
    HasCompactSupport (fun y => max 0 (heat t x y - r)) := by
  let A := 8*t*scaleCost d 2 * peak d (2*t)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (A/r+1))
  intro y hy
  have j : r < heat t x y := by
    by_contra! e
    exact hy (max_eq_left (sub_nonpos.mpr e))
  have b : dist y x ^ 2 * r ≤ A :=
    (mul_le_mul_of_nonneg_left (j.le.trans (heat_upper p h x y)) (sq_nonneg _)).trans
      ((displacement d h _).trans (mul_le_mul_of_nonneg_left
        (peak_bound d (by positivity) (sq_nonneg _)) (by unfold scaleCost; positivity)))
  rw [mem_closedBall]
  nlinarith [(le_div_iff₀ i).mpr b,sq_nonneg (dist y x-1)]

end
end LiYau.Book
