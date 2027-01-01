/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanFar
public import LeanPool.LiYau.Form.ClassMean

/-! # Controlling local signed error terms by one future value -/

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


variable {r a b s t : ℝ} {o x : X} {U : Set X} {f : ℝ → F} {v : ℝ → X → ℝ}

theorem wbe_mean_bound (hr : 0 < r) (j : meanWidth hc hC * r ≤ R)
    (ht : r ^ 2 ≤ b - a) (u : b - a ≤ 4 * r ^ 2) (i : dist x o ≤ r)
    (q : D.SmoothPatch (Icc a b) U f) (op : IsOpen U)
    (k : closedBall o (meanWidth hc hC * r) ⊆ U)
    (e : D.Matches U (f b) (v b)) (cx : ContinuousAt (v b) x) :
    meanLevel hc hC / (μ (ball o r)).toReal * (∫ y in ball o r, D.j (f a) y ∂μ) ≤ v b x := by
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicShort h d m
  have H := meanWidth_le hc hC
  have W4 : 4*r ≤ meanWidth hc hC*r := by gcongr
  have z (y : X) (hy : y ∈ ball x r) : dist y o ≤ 2*r := by
    rw [mem_ball] at hy
    linarith [dist_triangle y x o]
  have L := meanLevel_pos hc hC
  refine q.mean_at h K op (by nlinarith) (isCompact_closedBall _ _) k hr
    (fun y hy => mem_closedBall.mpr (by linarith [z y hy])) measurableSet_ball
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans k))
    (G.measure_ball_lt_top _ _) e cx (by positivity) ?_ ?_
  · intro s hs y hy w hw
    exact K.wbe_mean_far h d m hc Dbl hC W hR hr j hs.1 (hs.2.trans u) (z y hy)
      (le_of_not_ge (fun h => hw (mem_closedBall.mpr h)))
  intro y hy w hw
  exact K.wbe_mean_lower h d m hc Dbl hC W hR hr (by linarith) ht u (z y hy) (mem_ball.mp hw).le

theorem wbe_mean_pair (hr : 0 < r) (j : meanWidth hc hC * r ≤ R)
    (hs : a ≤ s) (ht : r ^ 2 ≤ b - s) (u : b - s ≤ 4 * r ^ 2) (i : dist x o ≤ r)
    (q : D.SmoothPatch (Icc a b) U f) (op : IsOpen U)
    (k : closedBall o (meanWidth hc hC * r) ⊆ U)
    (e : D.Matches U (f b) (v b)) (cx : ContinuousAt (v b) x)
    {w : Lp ℝ 2 μ} (pA : 0 ≤ A)
    (bw : ∀ᵐ y ∂μ, |w y| ≤ A * (μ (ball o r)).toReal⁻¹ ∧ (y ∉ ball o r → w y = 0)) :
    inner ℝ (D.j (f s)) w ≤ A / meanLevel hc hC * v b x := by
  let G := K.intrinsicShort h d m
  have z := K.wbe_mean_bound h d m hc Dbl hC W hR hr j ht u i
    ⟨q.1,fun t h => q.2 t (Icc_subset_Icc_left hs h)⟩ op k e cx
  have L := meanLevel_pos hc hC
  have H := meanWidth_le hc hC
  have W4 : 4*r ≤ meanWidth hc hC*r := by gcongr
  have : IsFiniteMeasure (μ.restrict (ball o r)) :=
    isFiniteMeasure_restrict.mpr (G.measure_ball_lt_top _ _).ne
  have I := ((Lp.memLp (D.j (f s))).restrict (ball o r)).integrable (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (div_nonneg pA L.le))
  rw [← mul_assoc,show A / meanLevel hc hC * (meanLevel hc hC / (μ (ball o r)).toReal)
    = A * (μ (ball o r)).toReal⁻¹ by rw [div_eq_mul_inv (meanLevel hc hC),
      ← mul_assoc,div_mul_cancel₀ _ L.ne'],L2.inner_def,← integral_const_mul,
    ← integral_indicator measurableSet_ball]
  apply integral_mono_ae (L2.integrable_inner _ _)
    ((integrable_indicator_iff measurableSet_ball).mpr (I.const_mul _))
  filter_upwards [bw,(q.2 s ⟨hs,by nlinarith⟩).1] with y hy hn
  simp only [RCLike.inner_apply, conj_trivial]
  by_cases by' : y ∈ ball o r
  · rw [indicator_of_mem by']
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hy.1)
      (hn (k (mem_closedBall.mpr (by linarith [mem_ball.mp by']))))
  simp [hy.2 by',indicator_of_notMem by']

end Kernel
end
end LiYau.FormData.IsDirichlet
