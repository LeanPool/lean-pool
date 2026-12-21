/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.FluxWindow
public import LeanPool.LiYau.Oscillation

/-! # Lower bounds for heat content on balls via the integrated flux -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}
variable {α C : ℝ} {w : F} {o : X}

namespace Kernel

include m K in
theorem mass_integrable_ball (ht : 0 < T) (o : X) (S : ℝ) :
    IntegrableOn (fun x => ∫ y, p T x y ∂μ) (ball o S) μ := by
  apply (integrableOn_const (h.intrinsic_ball_finite d m o S).ne (C := (1 : ℝ))).mono'
    ((StronglyMeasurable.integral_prod_right (f :=
      p T) (K.spatial T ht).stronglyMeasurable).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y => (K.pos _ ht x y).le))]
  exact K.mass_le_one ht x

include m K in
theorem mass_pair_upper (ht : 0 < T)
    (e : ⇑v =ᵐ[μ] (ball o S).indicator (fun _ => (1 : ℝ)))
    (i : ⇑(D.j w) =ᵐ[μ] LiYau.cutoff o (2 * R + 1) 1) :
    inner ℝ (D.j w) (h.heat T v) ≤ ∫ x in ball o S, ∫ y, p T x y ∂μ ∂μ := by
  rw [← h.heat_symm ht.le,L2.inner_def,← integral_indicator measurableSet_ball]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (h.heat T (D.j w)) v)
    ((K.mass_integrable_ball h d m ht o S).integrable_indicator measurableSet_ball)
  filter_upwards [e,K.heat_version ht (D.j w)] with x he hx
  change v x * h.heat T (D.j w) x ≤ _
  rw [he,hx,← K.pair_eq ht x i]
  by_cases a : x ∈ ball o S
  · rw [indicator_of_mem a,one_mul,indicator_of_mem a]
    exact integral_mono ((K.mem ht x).integrable_mul ((Lp.memLp _).ae_eq i)) (K.integrable ht x)
      (fun y => mul_le_of_le_one_right (K.pos _ ht x y).le (cutoff_mem one_pos y).2)
  simp [a]


include m K in
theorem mass_pair_lower (grow : ∀ r > 0, μ (ball o r) ≤ ENNReal.ofReal (C * exp (α * r)))
    (e : ⇑v =ᵐ[μ] (ball o S).indicator (fun _ => (1 : ℝ))) (hs : 0 < s) (l : s ≤ T) :
    inner ℝ v (h.heat s v) ≤ ∫ x in ball o S, ∫ y, p T x y ∂μ ∂μ := by
  let : ProperSpace X := h.intrinsic_proper d m
  have t := tendsto_const_nhds (x := ∫ x in ball o S, ∫ y, p T x y ∂μ ∂μ) |>.add
    ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2/s+4)*‖v‖^2 + |C|)).mul_const ‖s-T‖)
  simp only [mul_zero,zero_mul,add_zero] at t
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (4 * T * (5 * |α| + 2)),
    eventually_ge_atTop S] with R a b c
  have ll : LipschitzWith 1 (LiYau.cutoff o (2 * R + 1) 1) := by
    simpa using cutoff_lip (o := o) (r := 2 * R + 1) one_pos
  obtain ⟨w,i⟩ := lip_rep h d m ⟨_,ll⟩ (hasCompactSupport_cutoff (by linarith) one_pos)
  have j : ∀ᵐ x ∂μ, x ∉ ball o R → v x = 0 := by
    filter_upwards [e] with x hx h'
    rw [hx,indicator_of_notMem (mt (ball_subset_ball c (a := x)) h')]
  refine le_trans (h.heat_pair_mono (w := w) hs ?_ ?_)
    ((h.flux_window d m K grow a b j i hs l).trans
      (add_le_add_left (K.mass_pair_upper h d m (hs.trans_le l) e i) _))
  · filter_upwards [e] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  filter_upwards [e,i] with x hx hi
  rw [hx,hi]
  by_cases u : x ∈ ball o S
  · rw [indicator_of_mem u,cutoff_one (ball_subset_ball (show S ≤ 2 * R + 1 by linarith) u)]
  rw [indicator_of_notMem u]
  exact (cutoff_mem one_pos x).1

end Kernel
end
end LiYau.FormData.IsDirichlet
