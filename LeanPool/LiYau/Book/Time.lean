/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Rate
public import LeanPool.LiYau.Book.Limit
public import LeanPool.LiYau.Book.Graph

/-! # Strong time differentiability of the reflected rows -/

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

/-- The time derivative of the book kernel assembled from its two Gaussian terms. -/
def dt (t : ℝ) (x y : Point N d) :=
  rate d t (dist y x ^ 2) - reflect N * rate d t (dist y.flat (mirror x.flat) ^ 2)

theorem dt_deriv (h : 0 < t) (x y : Point N d) :
    HasDerivAt (fun s => heat s x y) (dt t x y) t :=
  (gauss_deriv d h _).sub ((gauss_deriv d h _).const_mul _)

theorem dt_cont (t : ℝ) (x : Point N d) : Continuous (dt t x) := by
  have b : Continuous (rate d t) := by
    unfold rate gaussian
    fun_prop
  exact (b.comp ((continuous_id.dist continuous_const).pow 2)).sub
    (continuous_const.mul (b.comp ((flat_lip.continuous.dist continuous_const).pow 2)))

/-- The Gaussian comparison constant used to dominate time derivatives. -/
def budget (d : ℕ) (t : ℝ) :=
  ((dim d/2+2)/(t / 2) * scaleCost d 2) * scaleCost d 4

theorem uniform_rate (h : 0 < t) (i : s ∈ Ioo (t / 2) (2 * t)) (p : 0 ≤ r) (q : r ≤ D) (d : ℕ) :
    |rate d s D| ≤ budget d t * gaussian d (4*t) r := by
  have j := dim_pos d
  have a := scale_pos d (by norm_num : (0:ℝ) < 2)
  have b := scale_pos d (by norm_num : (0:ℝ) < 4)
  have z : 0 < s := lt_trans (by positivity) i.1
  apply (rate_bound d z (p.trans q)).trans
  rw [budget,mul_assoc _ (scaleCost d 4)]
  apply mul_le_mul _ _ (gauss_pos d (by positivity) _).le (by positivity)
  · gcongr; exact i.1.le
  exact (window d h i.1 i.2 (p.trans q)).trans
    (mul_le_mul_of_nonneg_left (gauss_anti d (by positivity) q) b.le)

theorem dt_bound (p : 2 ≤ N) (h : 0 < t) (i : s ∈ Ioo (t / 2) (2 * t)) (x y : Point N d) :
    ‖dt s x y‖ ≤ ((2 * budget d t) * (N/2:ℝ)) * heat (4*t) x y := by
  have j := uniform_rate h i (sq_nonneg (dist y x)) le_rfl d
  have b := uniform_rate h i (sq_nonneg (dist y x))
    (pow_le_pow_left₀ dist_nonneg (reflected_far x y) 2) d
  have u : 0 ≤ budget d t := by
    have := dim_pos d
    unfold budget scaleCost
    positivity
  rw [dt,Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (reflect_bounds p).1]
  apply (add_le_add j ((mul_le_of_le_one_left (abs_nonneg _)
    (reflect_bounds p).2.le).trans b)).trans
  rw [← two_mul,← mul_assoc,mul_assoc _ ((N:ℝ)/2)]
  exact mul_le_mul_of_nonneg_left (heat_lower p (by positivity) x y) (by positivity)

theorem dt_mem (p : 2 ≤ N) (h : 0 < t) (x : Point N d) : MemLp (dt t x) 2 (μ N d) :=
  ((row_mem (by positivity : 0 < 4*t) x).const_mul ((2 * budget d t) * (N/2:ℝ))).mono'
    (dt_cont t x).aestronglyMeasurable (ae_of_all _ (dt_bound p h ⟨by linarith,by linarith⟩ x))

/-- A kernel row as an L² element at positive time, extended by zero. -/
def row (t : ℝ) (x : Point N d) : H N d :=
  if h : 0 < t then (row_mem h x).toLp _ else 0

theorem row_ae (h : 0 < t) (x : Point N d) : ⇑(row t x) =ᵐ[μ N d] heat t x := by
  rw [row,dite_eq_left h]
  exact (row_mem h x).coeFn_toLp

theorem row_derivative (p : 2 ≤ N) (h : 0 < t) (x : Point N d) :
    HasDerivAt (fun s => row s x) ((dt_mem p h x).toLp _) t := by
  have z {s : ℝ} (i : s ∈ Ioo (t / 2) (2*t)) : 0 < s := lt_trans (by positivity) i.1
  exact dominated_deriv (f := fun s => heat s x) (g := fun s => dt s x) isOpen_Ioo
    (convex_Ioo _ _) ⟨by linarith,by linarith⟩
    ((row_mem (by positivity : 0 < 4*t) x).const_mul ((2 * budget d t) * (N/2:ℝ)))
    (fun _ i => row_ae (z i) x) (dt_mem p h x).coeFn_toLp
    (fun _ i => dt_deriv (z i) x) (fun _ i => dt_bound p h i x)

end
end LiYau.Book
