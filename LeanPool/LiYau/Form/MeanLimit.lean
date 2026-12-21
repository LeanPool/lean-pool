/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEGaussian

/-! # Concentration at a point and a lower trace inequality -/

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


theorem wbe_ball_limit {r : ℝ} (hr : 0 < r) (x : X) :
    Tendsto (fun t => ∫ y in ball x r, p t x y ∂μ) (𝓝[>] 0) (𝓝 1) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicShort h d m
  obtain ⟨B,hB,q⟩ := tail_rate hc hC
  have E := tailScale_pos c
  have T := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < r^2/(4*tailScale c) by positivity)))
  have F : Tendsto (fun t => B * exp 1 * exp (-(r^2/(4*tailScale c*t)))) (𝓝[>] 0)
      (𝓝 0) := by
    simpa [Function.comp_def,← div_eq_mul_inv,div_div] using T.const_mul (B * exp 1)
  have U : Tendsto (fun t => ∫ y in (ball x r)ᶜ, p t x y ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact integral_nonneg fun y => (K.pos _ ht x y).le
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R^2)] with t ht
    have e : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht.1
    rw [← e]
    apply G.gaussian_tail hc Dbl hC (K.intrinsicShort_lip h d m W hC) hR ht.1 ht.2.le x _ hB q hr.le
    rw [e]
    exact K.mass_le_one ht.1 x
  have L := tendsto_const_nhds (x:=(1:ℝ)) |>.sub U
  rw [sub_zero] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact sub_eq_of_eq_add ((K.wbe_mass_tv h d m hc Dbl hC W hR).1 t ht x |>.symm.trans
    (integral_add_compl measurableSet_ball (K.integrable ht x)).symm)

theorem wbe_lower_trace {g : X → ℝ} {x : X}
    (i : MemLp g 2 μ) (n : ∀ᵐ y ∂μ, 0 ≤ g y)
    (cx : ContinuousAt g x) (q : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫ y, p t x y * g y ∂μ) ≤ M) :
    g x ≤ M := by
  by_contra! h'
  obtain ⟨L,hL,hg⟩ := exists_between h'
  obtain ⟨r,hr,l⟩ := Metric.mem_nhds_iff.mp (cx.preimage_mem_nhds (lt_mem_nhds hg))
  apply hL.not_ge
  have T := (K.wbe_ball_limit h d m hc Dbl hC W hR hr x).mul_const L
  rw [one_mul] at T
  apply le_of_tendsto T
  filter_upwards [q,self_mem_nhdsWithin] with t ht ht'
  refine le_trans ?_ ht
  rw [← integral_mul_const,← integral_indicator measurableSet_ball]
  apply integral_mono_ae (((K.integrable ht' x).mul_const _).indicator measurableSet_ball)
    ((K.mem ht' x).integrable_mul i)
  filter_upwards [n] with y hy
  by_cases z : y ∈ ball x r
  · rw [indicator_of_mem z]
    exact mul_le_mul_of_nonneg_left (le_of_lt (show L < g y from l z)) (K.pos _ ht' x y).le
  rw [indicator_of_notMem z]
  exact mul_nonneg (K.pos _ ht' x y).le hy

end Kernel
end
end LiYau.FormData.IsDirichlet
