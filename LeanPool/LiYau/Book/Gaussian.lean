/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Rows

/-! # Uniform Gaussian comparison and displacement bounds -/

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

/-- The Gaussian prefactor ratio when time is multiplied by k. -/
def scaleCost (d : ℕ) (k : ℝ) := k^(dim d / 2)

theorem scale_pos (d : ℕ) {k : ℝ} (p : 0 < k) : 0 < scaleCost d k := by
  unfold scaleCost
  positivity

theorem gauss_pos (d : ℕ) (h : 0 < t) (D : ℝ) : 0 < gaussian d t D := by
  unfold gaussian
  positivity

theorem gauss_anti (d : ℕ) (h : 0 < t) (a : r ≤ s) :
    gaussian d t s ≤ gaussian d t r := by
  unfold gaussian
  gcongr

theorem reflected_far (x y : Point N d) : dist y x ≤ dist y.flat (mirror x.flat) := by
  rw [distance,view]
  split
  · exact mirror_gap y.nonneg x.nonneg
  exact le_rfl

theorem heat_upper (p : 2 ≤ N) (h : 0 < t) (x y : Point N d) :
    heat t x y ≤ gaussian d t (dist y x ^ 2) :=
  sub_le_self _ (mul_nonneg (reflect_bounds p).1 (gauss_pos d h _).le)

theorem heat_lower (p : 2 ≤ N) (h : 0 < t) (x y : Point N d) :
    gaussian d t (dist y x ^ 2) ≤ (N:ℝ) / 2 * heat t x y := by
  have b := gauss_anti d h (pow_le_pow_left₀ dist_nonneg (reflected_far x y) 2)
  have m := mul_le_mul_of_nonneg_left b (reflect_bounds p).1
  unfold heat
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left m _) (by positivity))
  have i : 0 < (N:ℝ) := by linarith [pages p]
  unfold reflect
  apply le_of_eq
  field_simp
  ring

theorem gauss_double (d : ℕ) (h : 0 < t) (D : ℝ) :
    gaussian d t D = scaleCost d 2 * gaussian d (2*t) D * exp (-D/(8*t)) := by
  rw [gaussian,gaussian,show 4*π*(2*t) = 2*(4*π*t) by ring,scaleCost,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← mul_assoc,
    ← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show dim d / 2 + -dim d / 2 = 0 by ring, Real.rpow_zero, one_mul,
    mul_assoc _ (exp _) (exp _), ← Real.exp_add]
  congr 2
  ring

theorem displacement (d : ℕ) (h : 0 < t) (D : ℝ) :
    D * gaussian d t D ≤ (8*t*scaleCost d 2) * gaussian d (2*t) D := by
  have z : D * exp (-D/(8*t)) ≤ 8*t := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have q := Real.add_one_le_exp (D/(8*t))
    have r : D/(8*t) ≤ exp (D/(8*t)) := by linarith
    rwa [div_le_iff₀ (by positivity),mul_comm] at r
  rw [gauss_double d h]
  convert mul_le_mul_of_nonneg_right z
    (mul_pos (scale_pos d (by norm_num : (0 : ℝ) < 2))
      (gauss_pos d (by positivity : 0 < 2 * t) D)).le using 1 <;> ring

end
end LiYau.Book
