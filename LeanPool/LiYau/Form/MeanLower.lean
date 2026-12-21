/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEGaussian
public import LeanPool.LiYau.Row.Scale

/-! # A positive heat level on a fixed multiple of the diffusion scale -/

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


/-- The positive lower bound in the mean comparison obtained from the near-diagonal chain. -/
def meanLevel (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  exp (-|log (chainBase c (nearRadius C) (nearMass c (rowTail_small hc hC).choose))| *
    (2+9/(nearRadius C/2)^2)) / (2*c^2)

omit K m hc Dbl hC W hR in
theorem meanLevel_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < meanLevel hc hC := by
  unfold meanLevel
  positivity

theorem wbe_mean_lower {r t : ℝ} (hr : 0 < r) (j : 2 * r ≤ R)
    (ht : r ^ 2 ≤ t) (u : t ≤ 4 * r ^ 2) {o x y : X}
    (i : dist x o ≤ 2 * r) (k : dist y o ≤ r) :
    2 * (meanLevel hc hC / (μ (ball o r)).toReal) ≤ p t x y := by
  let G := K.intrinsicShort h d m
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have H := K.wbe_gaussian_lower h d m hc Dbl hC W hR
    (rowTail_small hc hC).choose_spec.1 (rowTail_small hc hC).choose_spec.2 t0 x y
  have e : 0 < nearRadius C := by unfold nearRadius; positivity
  have q : 1+t/R^2+dist x y^2/((nearRadius C/2)^2*t) ≤ 2+9/(nearRadius C/2)^2 := by
    have q₁ : t/R^2 ≤ 1 := by rw [div_le_one (by positivity)];nlinarith
    have q₂ : dist x y^2/((nearRadius C/2)^2*t) ≤ 9/(nearRadius C/2)^2 := by
      have l : dist x y ≤ 3*r := by linarith [dist_triangle_right x y o]
      rw [mul_comm _ t,← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ t0).mpr
        (by nlinarith [pow_le_pow_left₀ dist_nonneg l 2])) (by positivity)
    linarith
  have V : G.V x (√t) ≤ c^2 * G.V o r := by
    refine le_trans (b := G.V o (2*(2*r))) ?_ ?_
    · apply ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
      apply measure_mono
      intro z hz
      have s : √t ≤ 2*r := (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z x o]
    rw [sq,mul_assoc]
    exact (G.volume_double hc Dbl (by positivity) j o).trans
      (mul_le_mul_of_nonneg_left (G.volume_double hc Dbl hr (by linarith) o) (by linarith))
  have v : 0 < (μ (ball o r)).toReal := G.V_pos o hr
  unfold meanLevel
  rw [div_div]
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  have l := H.trans (mul_le_mul_of_nonneg_right V (K.pos _ t0 x y).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2 by norm_num) |>.trans_eq ?_)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonpos_left q (neg_nonpos.mpr (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity))
  · change 2*(c^2*(μ (ball o r)).toReal*p t x y) = _
    ring

end Kernel
end
end LiYau.FormData.IsDirichlet
