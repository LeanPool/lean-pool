/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import LeanPool.LiYau.Form.Mollify

/-! # A common sequence of normalized time mollifiers -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace LiYau.FormData

/-- A smooth temporal cutoff supported in the interval of radius `1 / (n + 1)`. -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,by exact half_lt_self (by positivity)⟩

/-- The temporal cutoff normalized to have integral one. -/
noncomputable def kernel (n : ℕ) := (bump n).normed volume

lemma radius_limit : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {X : Type*} [TopologicalSpace X]

/-- Joint local uniform convergence, with a spatial parameter. Only time
slices need to be measurable outside the open set of continuity. -/
theorem smoothTime_uniform {U : Set (ℝ × X)} (ho : IsOpen U) {v : ℝ → X → F}
    (hm : ∀ x, AEStronglyMeasurable (fun s => v s x) volume)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) U) :
    TendstoLocallyUniformlyOn
      (fun n (q : ℝ × X) => smoothTime (fun s => v s q.2) (kernel n) q.1)
      (fun q => v q.1 q.2) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro q hq
  rw [ho.nhdsWithin_eq hq]
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 q
  have h := hc.continuousAt (ho.mem_nhds hq)
  have ht : Tendsto (fun i : ℕ × ℝ × X => i.2.1) l (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have hx : Tendsto (fun i : ℕ × ℝ × X => i.2.2) l (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  have hh := ContDiffBump.convolution_tendsto_right (μ := volume)
    (φ := fun i : ℕ × ℝ × X => bump i.1) (g := fun i s => v s i.2.2)
    (radius_limit.comp tendsto_fst) (Eventually.of_forall fun i => hm i.2.2)
    (h.tendsto.comp (tendsto_snd.prodMk_nhds (hx.comp tendsto_fst))) ht
  simp only [smoothTime,kernel,convolution_flip]
  exact ((h.tendsto.comp tendsto_snd).prodMk_nhds hh).mono_right (nhds_le_uniformity _)

variable [MeasurableSpace X] {μ : Measure X} {D : FormData μ F}
  {f : ℝ → F} {O : Set X}

/-- One sequence works for every derivative order and every interior interval. -/
theorem Equation.approx {a b c d : ℝ} (he : D.Equation (Icc a b) O f)
    (hf : MemLp f 2 volume) (ha : a < c) (hb : d < b) :
    ∀ᶠ n in atTop, ContDiff ℝ ∞ (smoothTime f (kernel n)) ∧
      ∀ k : ℕ, D.Equation (Icc c d) O (iteratedDeriv k (smoothTime f (kernel n))) := by
  filter_upwards [radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hn'
  have hk : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
  have hc : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
  refine ⟨smoothTime_smooth hf hk hc,he.regularize hf hk hc isCompact_Icc ?_⟩
  intro t ht s hs
  rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hs
  rw [interior_Icc] at ht ⊢
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

end LiYau.FormData
