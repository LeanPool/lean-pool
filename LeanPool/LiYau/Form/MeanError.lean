/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanEdge
public import LeanPool.LiYau.Form.ScaledCut

/-! # The edge error in the localized heat equation -/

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


/-- The combined kernel and cutoff-gradient errors in the mean comparison. -/
def meanError (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  meanFar hc hC * |wbeCutConstant c C| + 2*wbeCutSlope c C * meanSlope hc hC

omit K m hc Dbl hC W hR in
theorem meanError_nonneg (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 ≤ meanError hc hC := by
  have a := meanFar_pos hc hC
  have b := meanSlope_pos hc hC
  unfold meanError wbeCutSlope
  positivity

theorem wbe_mean_error_near {r t : ℝ} (hr : 0 < r) (j : r ≤ R)
    (ht : 0 < t) (u : t ≤ r ^ 2) {o x : X} (hx : dist o x ≤ r / 4) {χ g : X → ℝ}
    (q : h.SpatialCut d o (r / 2) M χ g) (k : tsupport χ ⊆ ball o r)
    (l : ∀ᵐ y ∂μ, |g y| ≤ wbeCutConstant c C / r ^ 2)
    (z : ∀ᵐ y ∂μ, √(h.localGamma d χ y) ≤ wbeCutSlope c C / r)
    {w : Lp ℝ 2 μ} (e : ⇑w =ᵐ[μ] fun y =>
      p t x y * g y + 2 * h.localBilin d χ (p t x) y) :
    ∀ᵐ y ∂μ, |w y| ≤ meanError hc hC / r^2 * (μ (ball x r)).toReal⁻¹ ∧
      (y ∉ ball o r → w y = 0) := by
  have E := q.flat h d (isClosed_tsupport χ).isOpen_compl (u := 0)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  have A := meanError_nonneg hc hC
  have B := meanFar_pos hc hC
  filter_upwards [q.flat h d isOpen_ball q.one,E,h.localBilin_cs d χ (p t x),l,z,e,
    K.wbe_far_slope h d m hc Dbl hC W hR hr j ht u x] with y hi he cs hl hz hw hs
  have F (H : g y = 0 ∧ h.localGamma d χ y = 0) : w y = 0 := by
    rw [H.2,sqrt_zero,zero_mul,abs_nonpos_iff] at cs
    simp [hw,H.1,cs]
  refine ⟨?_,fun hy => F (he (mt (@k y) hy))⟩
  by_cases i : y ∈ ball o (r/2)
  · rw [F (hi i),abs_zero]; positivity
  have d₀ : r/4 ≤ dist x y := by
    rw [mem_ball,dist_comm] at i
    linarith [dist_triangle o x y]
  have G := K.wbe_far_edge h d m hc Dbl hC W hR hr j ht u (o:=x)
    (by simpa using hr.le) d₀
  have H := G.trans (mul_le_of_le_one_right (by positivity)
    (div_le_one_of_le₀ u (sq_nonneg _)))
  rw [hw]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (K.pos _ ht x y),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have I := hl.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have J := cs.trans (mul_le_mul hz (hs d₀) (sqrt_nonneg _) ((sqrt_nonneg _).trans hz))
  refine (add_le_add (mul_le_mul H I (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left J zero_le_two)).trans_eq ?_
  unfold meanError
  ring

theorem wbe_mean_error {r t : ℝ} (hr : 0 < r) (j : r ≤ R)
    (ht : 0 < t) (u : t ≤ r ^ 2) {o : X} {χ g : X → ℝ}
    (q : h.SpatialCut d o (r / 2) M χ g) (k : tsupport χ ⊆ ball o r)
    (l : ∀ᵐ y ∂μ, |g y| ≤ wbeCutConstant c C / r ^ 2)
    (z : ∀ᵐ y ∂μ, √(h.localGamma d χ y) ≤ wbeCutSlope c C / r)
    {w : Lp ℝ 2 μ} (e : ⇑w =ᵐ[μ] fun y =>
      p t o y * g y + 2 * h.localBilin d χ (p t o) y) :
    ∀ᵐ y ∂μ, |w y| ≤ meanError hc hC / r^2 * (μ (ball o r)).toReal⁻¹ ∧
      (y ∉ ball o r → w y = 0) := by
  exact K.wbe_mean_error_near h d m hc Dbl hC W hR hr j ht u (o:=o) (x:=o)
    (by rw [dist_self]; positivity) q k l z e

end Kernel
end
end LiYau.FormData.IsDirichlet
