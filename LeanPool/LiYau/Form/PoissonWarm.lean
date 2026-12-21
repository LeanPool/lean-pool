/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Scale
public import LeanPool.LiYau.Form.WBEGaussian

/-! # Heat regularization of a compactly supported source bounded near one point -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

variable {r t : ℝ} {o : X} {g : X → ℝ}

theorem wbe_warm_source (hr : 0 < r) (j : r ≤ R)
    (a : MemLp g 2 μ) (k : ∀ᵐ x ∂μ, x ∉ ball o r → g x = 0)
    (b : 0 ≤ M) (l : ∀ᵐ x ∂μ, x ∈ ball o (r / 2) → |g x| ≤ M) :
    ∃ B ≥ 0, ∀ t > 0, t ≤ r^2 →
      (∃ N ≥ 0, ∀ x, |∫ y, p t x y * g y ∂μ| ≤ N) ∧
      ∀ x ∈ ball o (r/4), |∫ y, p t x y * g y ∂μ| ≤ M + B*t := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  have i : Integrable g μ := by
    have : IsFiniteMeasure (μ.restrict (ball o r)) :=
      isFiniteMeasure_restrict.mpr (G.measure_ball_lt_top o r).ne
    have y := (a.restrict (ball o r)).integrable (by norm_num)
    exact (integrable_indicator_iff measurableSet_ball).mpr y |>.congr
      (by filter_upwards [k] with x hx; by_cases e : x ∈ ball o r
          · rw [indicator_of_mem e]
          rw [indicator_of_notMem e,hx e])
  let V := (G.V o r)⁻¹
  have v : 0 ≤ V := (inv_nonneg.mpr (G.V_pos o hr).le)
  let A := wbeHeight hc hC * (c^2 * V * decayCost c (16*(16*tailScale c)))/r^2
  have H := wbeHeight_pos hc hC
  have e : 0 ≤ A := by unfold A decayCost; positivity
  have n : 0 ≤ ∫ y, |g y| ∂μ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨A * ∫ y, |g y| ∂μ,mul_nonneg e n,?_⟩
  intro t ht w
  have z := w.trans (pow_le_pow_left₀ hr.le j 2)
  have f (x y) := K.wbe_gaussian_upper h d m hc Dbl hC W hR ht z x y
  have d₁ := tailScale_pos c
  constructor
  · let Q := wbeHeight hc hC * (c^2 * V * (√t/r)^(-logb 2 c))
    have r₁ : 0 ≤ Q := by unfold Q; positivity
    refine ⟨Q * ∫ y, |g y| ∂μ,mul_nonneg r₁ n,fun x => ?_⟩
    rw [← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae ((K.mem ht x).integrable_mul a).abs (i.abs.const_mul Q)
    filter_upwards [k] with y hy
    rw [Pi.mul_apply,abs_mul,abs_of_pos (K.pos _ ht x y)]
    by_cases hyo : y ∈ ball o r
    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [K.symm _ ht]
      exact (f y x).trans ((mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
        (mul_le_mul_of_nonneg_left (G.inverse_volume hc Dbl hr j ht w
          (by rw [dist_comm]; exact (mem_ball.mp hyo).le : dist o y ≤ r)) H.le))
    simp [hy hyo]
  intro x hx
  have F : ∀ᵐ y ∂μ, |p t x y * g y| ≤ p t x y * M + A*t*|g y| := by
    filter_upwards [l] with y hy
    rw [abs_mul,abs_of_pos (K.pos _ ht x y)]
    by_cases u : y ∈ ball o (r/2)
    · exact (mul_le_mul_of_nonneg_left (hy u) (K.pos _ ht x y).le).trans
        (le_add_of_nonneg_right (by positivity))
    apply le_add_of_nonneg_of_le (mul_nonneg (K.pos _ ht x y).le b)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [mem_ball,dist_comm] at hx
    rw [mem_ball,dist_comm] at u
    have s := G.far_scale hc Dbl hr j ht w (show dist o x ≤ r by linarith)
      (show r/4 ≤ dist x y by linarith [dist_triangle o x y])
      (show 0 < 16*tailScale c by positivity)
    apply (f x y).trans
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left s H.le).trans_eq ?_
    unfold A V
    ring
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono_ae ((K.mem ht x).integrable_mul a).abs
    (((K.integrable ht x).mul_const M).add (i.abs.const_mul (A*t))) F)
  rw [integral_add' ((K.integrable ht x).mul_const M) (i.abs.const_mul (A*t)),
    integral_mul_const,integral_const_mul,mul_right_comm A]
  exact add_le_add (mul_le_of_le_one_left b (K.mass_le_one ht x)) le_rfl

end Kernel
end
end LiYau.FormData.IsDirichlet
