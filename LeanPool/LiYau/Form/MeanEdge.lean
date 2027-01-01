/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanFar
public import LeanPool.LiYau.Form.GradientGauss

/-! # Bounds for the localized kernel and its spatial slope -/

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


/-- The bound for the spatial gradient on the outer annulus of the mean estimate. -/
def meanSlope (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  spatialCost hc hC * c^2 * decayCost c (16*(128*tailScale c))

omit K m hc Dbl hC W hR in
theorem spatialCost_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < spatialCost hc hC := by
  have a := wbeHeight_pos hc hC
  have b := timeCost_pos hc hC
  unfold spatialCost interiorCost
  positivity

omit K m hc Dbl hC W hR in
theorem meanSlope_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < meanSlope hc hC := by
  have i := spatialCost_pos hc hC
  unfold meanSlope decayCost
  positivity

theorem wbe_far_slope {r t : ℝ} (hr : 0 < r) (j : r ≤ R)
    (ht : 0 < t) (u : t ≤ r ^ 2) (o : X) :
    ∀ᵐ y ∂μ, r/4 ≤ dist o y → √(h.localGamma d (p t o) y) ≤
      meanSlope hc hC / r * (μ (ball o r)).toReal⁻¹ := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  have b := tailScale_pos c
  have e := spatialCost_pos hc hC
  have f := meanSlope_pos hc hC
  filter_upwards [K.wbe_spatial_gaussian h d m hc Dbl hC W hR ht (by nlinarith) o] with y hy k
  have z := G.far_scale hc Dbl hr j ht u (o:=o) (by simpa using hr.le) k
    (show 0 < 128*tailScale c by positivity)
  rw [mul_assoc] at hy
  refine hy.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans ?_)
  change spatialCost hc hC / √t * (c^2*(μ (ball o r)).toReal⁻¹ * _ * _) ≤ _
  calc
    _ = meanSlope hc hC / r * (μ (ball o r)).toReal⁻¹ * (√t/r) := by
      unfold meanSlope
      field_simp
      rw [sq_sqrt ht.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
      (by simpa [sqrt_sq hr.le] using sqrt_le_sqrt u) hr.le)

theorem wbe_mean_start {r t : ℝ} (hr : 0 < r) (j : r ≤ R)
    (ht : r ^ 2 / 2 ≤ t) (u : t ≤ r ^ 2) (o y : X) :
    p t o y ≤ wbeHeight hc hC * c * (μ (ball o r)).toReal⁻¹ := by
  let G := K.intrinsicShort h d m
  have b := tailScale_pos c
  have t0 : 0 < t := by nlinarith
  have e := wbeHeight_pos hc hC
  have z : G.V o r ≤ c * G.V o (√t) := by
    refine le_trans ?_ (G.volume_double hc Dbl (sqrt_pos.mpr t0) (by
      exact ((sqrt_le_sqrt u).trans_eq (sqrt_sq hr.le)).trans j) o)
    apply ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    apply measure_mono
    apply ball_subset_ball
    nlinarith [sqrt_nonneg t,sq_sqrt t0.le]
  refine (K.wbe_gaussian_upper h d m hc Dbl hC W hR t0 (by nlinarith) o y).trans
    ((mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ e.le
  rw [← div_eq_mul_inv,← one_div]
  change 1 / G.V o (√t) ≤ c / G.V o r
  rw [div_le_div_iff₀ (G.V_pos o (sqrt_pos.mpr t0)) (G.V_pos o hr),one_mul]
  exact z

end Kernel
end
end LiYau.FormData.IsDirichlet
