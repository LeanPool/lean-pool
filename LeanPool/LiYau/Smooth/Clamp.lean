/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Smooth contractions converging to the Markov truncation -/

@[expose] public section

open Filter Topology Real
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section

/-- A smooth approximation to the absolute value function. -/
def rounded (n : ℕ) (x : ℝ) : ℝ := √(x^2 + 1/((n:ℝ)+1))

theorem rounded_smooth (n : ℕ) : ContDiff ℝ ∞ (rounded n) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun x =>
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))

theorem rounded_bound (n : ℕ) (x : ℝ) : |deriv (rounded n) x| ≤ 1 := by
  have d : HasDerivAt (rounded n) (x / rounded n x) x := by
    convert (((hasDerivAt_id' x).pow 2).add_const (1/((n:ℝ)+1))).sqrt
      (by dsimp; positivity) using 1 <;> try rfl
    simp [rounded]
    ring
  rw [d.deriv,abs_div,abs_of_nonneg (show 0 ≤ rounded n x from sqrt_nonneg _)]
  apply (div_le_iff₀ (by unfold rounded; positivity)).mpr
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (by positivity))

/-- A smooth approximation to the clamp onto the unit interval, normalized at zero. -/
def smoothClamp (n : ℕ) (x : ℝ) :=
  (rounded n x - rounded n (x-1) - (rounded n 0 - rounded n (0-1))) / 2

theorem smoothClamp_zero (n : ℕ) : smoothClamp n 0 = 0 := by simp [smoothClamp]

theorem smoothClamp_smooth (n : ℕ) : ContDiff ℝ ∞ (smoothClamp n) :=
  (((rounded_smooth n).sub ((rounded_smooth n).comp
    (contDiff_id.sub contDiff_const))).sub contDiff_const).div_const _

theorem smoothClamp_bound (n : ℕ) (x : ℝ) : |deriv (smoothClamp n) x| ≤ 1 := by
  have d := (rounded_smooth n).differentiable (by simp)
  have b : HasDerivAt (smoothClamp n)
      ((deriv (rounded n) x - deriv (rounded n) (x-1))/2) x := by
    have j := ((d (x-1)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const 1))
    rw [mul_one] at j
    exact (((d x).hasDerivAt.sub j).sub_const _).div_const _
  rw [b.deriv,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (deriv (rounded n) x) (deriv (rounded n) (x-1)),
    rounded_bound n x,rounded_bound n (x-1)]

theorem smoothClamp_le (n : ℕ) (x : ℝ) : ‖smoothClamp n x‖ ≤ ‖x‖ := by
  have l : LipschitzWith 1 (smoothClamp n) := lipschitzWith_of_nnNorm_deriv_le
    ((smoothClamp_smooth n).differentiable (by simp)) fun z => smoothClamp_bound n z
  simpa [smoothClamp_zero] using l.dist_le_mul x 0

theorem smoothClamp_limit (x : ℝ) :
    Tendsto (fun n => smoothClamp n x) atTop (𝓝 (min 1 (max 0 x))) := by
  have t (y : ℝ) : Tendsto (fun n => rounded n y) atTop (𝓝 |y|) := by
    rw [← Real.sqrt_sq_eq_abs]
    simpa only [add_zero] using!
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.const_add (y^2)).sqrt
  convert (((t x).sub (t (x-1))).sub ((t 0).sub (t (0-1)))).div_const 2 using 2 <;> try rfl
  simp only [abs_zero,zero_sub,abs_neg,abs_one]
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,min_eq_right zero_le_one,abs_of_nonpos h,abs_of_nonpos (by linarith : x-1 ≤
    0)]
    ring
  rw [max_eq_right h,abs_of_nonneg h]
  rcases le_total x 1 with i|i
  · rw [min_eq_right i,abs_of_nonpos (by linarith : x-1 ≤ 0)]
    ring
  rw [min_eq_left i,abs_of_nonneg (by linarith : 0 ≤ x-1)]
  ring

end
end LiYau.Horizontal
