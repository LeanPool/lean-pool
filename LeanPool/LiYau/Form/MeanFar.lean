/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanLower

/-! # Uniform separation of a positive heat level from the lateral boundary -/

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


/-- The far-field Gaussian bound used in the mean comparison. -/
def meanFar (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  wbeHeight hc hC * c^2 * decayCost c (16*(16*tailScale c))

/-- The cutoff width chosen to make the far-field error small compared with the lower bound. -/
def meanWidth (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  4 + √(4*meanFar hc hC / meanLevel hc hC)

omit K m hc Dbl hC W hR in
theorem meanFar_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < meanFar hc hC := by
  have i := wbeHeight_pos hc hC
  unfold meanFar decayCost
  positivity

omit K m hc Dbl hC W hR in
theorem meanWidth_le (hc : 1 ≤ c) (hC : 0 ≤ C) : 4 ≤ meanWidth hc hC :=
  le_add_of_nonneg_right (sqrt_nonneg _)

theorem wbe_far_edge {r t : ℝ} (hr : 0 < r) (j : r ≤ R)
    (ht : 0 < t) (u : t ≤ r ^ 2) {o x y : X}
    (i : dist o x ≤ r) (k : r / 4 ≤ dist x y) :
    p t x y ≤ meanFar hc hC * (μ (ball o r)).toReal⁻¹ * (t/r^2) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  have b := tailScale_pos c
  have z := G.far_scale hc Dbl hr j ht u i k (show 0 < 16*tailScale c by positivity)
  have f := K.wbe_gaussian_upper h d m hc Dbl hC W hR ht (by nlinarith) x y
  rw [mul_assoc] at f
  refine f.trans ((mul_le_mul_of_nonneg_left z (wbeHeight_pos hc hC).le).trans_eq ?_)
  unfold meanFar
  change _ * (c^2*(μ (ball o r)).toReal⁻¹ * _ * _) = _
  ring

theorem wbe_mean_far {r t : ℝ} (hr : 0 < r) (j : meanWidth hc hC * r ≤ R)
    (ht : 0 < t) (u : t ≤ 4 * r ^ 2) {o x y : X}
    (i : dist x o ≤ 2 * r) (k : meanWidth hc hC * r ≤ dist y o) :
    p t x y ≤ meanLevel hc hC / (μ (ball o r)).toReal := by
  let G := K.intrinsicShort h d m
  have H := meanWidth_le hc hC
  have W4 : 4*r ≤ meanWidth hc hC*r := by gcongr
  have B : 0 < meanWidth hc hC*r := by linarith
  have V : 0 < (μ (ball o r)).toReal := G.V_pos o hr
  have V' : (μ (ball o r)).toReal ≤ (μ (ball o (meanWidth hc hC*r))).toReal :=
    ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
      (measure_mono (ball_subset_ball (by linarith)))
  have F := meanFar_pos hc hC
  have L := meanLevel_pos hc hC
  refine (K.wbe_far_edge h d m hc Dbl hC W hR B j ht (by nlinarith)
    (o:=o) (x:=x) (y:=y) (by rw [dist_comm];linarith)
    (by linarith [dist_triangle_left y o x, dist_triangle y x o,dist_comm x y])).trans ?_
  rw [mul_right_comm,div_eq_mul_inv (meanLevel hc hC)]
  refine mul_le_mul ?_ (by simpa only [one_div] using one_div_le_one_div_of_le V V')
    (by positivity) L.le
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_pow]
  have z := sq_sqrt (show 0 ≤ 4*meanFar hc hC / meanLevel hc hC by positivity)
  have a : 4*meanFar hc hC / meanLevel hc hC ≤ meanWidth hc hC^2 := by
    unfold meanWidth
    nlinarith [sqrt_nonneg (4*meanFar hc hC / meanLevel hc hC)]
  rw [div_le_iff₀ L] at a
  exact (mul_le_mul_of_nonneg_left u F.le).trans (by
    linarith [mul_le_mul_of_nonneg_right a (sq_nonneg r)])

end Kernel
end
end LiYau.FormData.IsDirichlet
