/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Variance
public import LeanPool.LiYau.Book.Radial

/-! # Small-time convergence on Lipschitz representatives -/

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

/-- The uniform coefficient in the initial-time moment estimate for a book heat row. -/
def momentCost (N d : ℕ) := 8 * scaleCost d 2 * ((N:ℝ)/2)

theorem moment (p : 2 ≤ N) (h : 0 < t) (x y : Point N d) :
    dist y x ^ 2 * heat t x y ≤ momentCost N d * t * heat (2*t) x y := by
  apply (mul_le_mul_of_nonneg_left (heat_upper p h x y) (sq_nonneg _)).trans
  apply (displacement d h _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (heat_lower p (by positivity : 0 < 2*t) x y)
    (by unfold scaleCost; positivity))
  unfold momentCost
  exact le_of_eq (by ring)

theorem applyRow_eq (h : 0 < t) {a : H N d} (e : ⇑a =ᵐ[μ N d] f) (x : Point N d) :
    applyRow t a x = inner ℝ (row t x) a ∧
      applyRow t a x = ∫ y, heat t x y * f y ∂μ N d := by
  constructor
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [row_ae h x] with y hy
    rw [hy,Real.inner_apply,mul_comm]
  apply integral_congr_ae
  filter_upwards [e] with y hy
  rw [hy]

theorem initial_bound (p : 2 ≤ N) (h : 0 < t) {a : H N d} (e : ⇑a =ᵐ[μ N d] f)
    (l : LipschitzWith K f) (x : Point N d) (r : ℝ) (i : 0 < r) :
    ‖applyRow t a x - f x‖ ≤ r + ((K:ℝ)^2/r) * (momentCost N d * t) := by
  have b : Integrable (fun y => heat t x y * f y) (μ N d) :=
    (row_mem h x).integrable_mul ((Lp.memLp a).ae_eq e)
  rw [(applyRow_eq h e x).2]
  have z : f x = ∫ y, heat t x y * f x ∂μ N d := by rw [integral_mul_const,row_mass h,one_mul]
  conv_lhs => rhs; rw [z]
  rw [← integral_sub b ((row_int h x).mul_const _)]
  let M := (K:ℝ)^2/r
  have j := (row_int h x).const_mul r
  have k := (row_int (by positivity : 0 < 2*t) x).const_mul (M*(momentCost N d*t))
  apply (norm_integral_le_of_norm_le (j.add k) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add j k,integral_const_mul,integral_const_mul,row_mass h,
      row_mass (by positivity),mul_one,mul_one]
  filter_upwards with y
  rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (heat_pos p h x y),
    ← dist_eq_norm,Pi.add_apply]
  have q : K * dist y x ≤ r + M * dist y x ^ 2 := by
    unfold M
    field_simp
    nlinarith [sq_nonneg ((K:ℝ) * dist y x - r)]
  apply (mul_le_mul_of_nonneg_left ((l.dist_le_mul y x).trans q) (heat_pos p h x y).le).trans
  have w := mul_le_mul_of_nonneg_left (moment p h x y) (show 0 ≤ M by unfold M;positivity)
  linarith

theorem initial (p : 2 ≤ N) {a : H N d} (e : ⇑a =ᵐ[μ N d] f) (l : LipschitzWith K f)
    (x : Point N d) : Tendsto (fun s => applyRow s a x) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε i
  have b : Continuous (fun t : ℝ => ε/2 + ((K:ℝ)^2/(ε/2)) * (momentCost N d * t)) := by fun_prop
  have q := (b.tendsto 0).eventually (gt_mem_nhds (show ε/2 + ((K:ℝ)^2/(ε/2)) *
    (momentCost N d * 0) < ε by simpa using half_lt_self i))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds q] with t ht h
  rw [dist_eq_norm]
  exact (initial_bound p ht e l x _ (half_pos i)).trans_lt h

end
end LiYau.Book
