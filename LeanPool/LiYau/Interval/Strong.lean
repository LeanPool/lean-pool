/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Operator

/-! # Strong continuity for arbitrary square-integrable initial data -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

theorem P_norm {t : ℝ} (ht : 0 ≤ t) : ‖P t‖ = 1 := by
  apply le_antisymm
  · exact (P t).opNorm_le_bound zero_le_one fun f => by simpa using P_norm_le t f
  have hn : 0 < ‖form.j (mode 0)‖ := norm_pos_iff.mpr (by
    intro h
    exact mode_ne_zero 0 (dirichlet.injective (h.trans (map_zero form.j).symm)))
  have hb := (P t).le_opNorm (form.j (mode 0))
  rw [P_mode ht,show decay 0 t = 1 by simp [decay,rate,freq],one_smul] at hb
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hn

private lemma continuous_span {f : H}
    (hf : f ∈ Submodule.span ℝ (range (fun n => form.j (mode n)))) :
    ContinuousOn (fun t => P t f) (Ici 0) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    have hc : Continuous (fun t => decay n t • form.j (mode n)) := by unfold decay; fun_prop
    exact hc.continuousOn.congr fun t ht => P_mode ht n
  | zero => simp [continuousOn_const]
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul]; exact (continuousOn_const (c := a)).smul hx

/-- Approximation by a single cosine polynomial controls the error at
both times, uniformly even as t approaches zero. -/
theorem P_continuous (f : H) : ContinuousOn (fun t => P t f) (Ici 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr mode_complete
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp (hd f) (ε/3) (by positivity)
  obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (continuous_span hg t ht)
    (ε/3) (by positivity)
  refine ⟨δ,hδ,fun s hs hst => ?_⟩
  have h1 := (P_dist_le s f g).trans_lt hfg
  have h2 := he hs hst
  have h3 := (P_dist_le t g f).trans_lt (by rwa [dist_comm] : dist g f < ε/3)
  exact lt_of_le_of_lt (dist_triangle (P s f) (P s g) (P t f))
    (by linarith [dist_triangle (P s g) (P t g) (P t f)])

theorem P_strong (f : H) : Tendsto (fun t => P t f) (𝓝[>] 0) (𝓝 f) := by
  have h := (P_continuous f 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simpa only [P_zero] using h

lemma heat_error {f : X → ℝ} (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    (∫ x, (heat t f x - f x)^2) = ‖P t (hf.toLp f) - hf.toLp f‖^2 := by
  let u := hf.toLp f
  have hu : ⇑u =ᵐ[volume] f := hf.coeFn_toLp
  have he (x : X) : heat t u x = heat t f x := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [hy]
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (P t u) u,P_ae ht u,hu] with x hx hp hf'
  change _ = (P t u - u : H) x ^ 2
  rw [hx,Pi.sub_apply,hp,he,hf']

/-- The integral formulation of strong continuity, for all L² representatives. -/
theorem heat_strong {f : X → ℝ} (hf : MemLp f 2 volume) :
    (∀ t > 0, Integrable (fun x => (heat t f x - f x)^2) volume) ∧
    Tendsto (fun t => ∫ x, (heat t f x - f x)^2) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro t ht
    exact ((heat_memLp ht (hf.integrable (by norm_num))).sub hf).integrable_sq
  have h := ((P_strong (hf.toLp f)).sub (tendsto_const_nhds (x := hf.toLp f))).norm.pow 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heat_error hf ht).symm

/-- The exact strong continuity hypothesis in GradientKernel. -/
theorem l2_strong (f : X → ℝ) (hl : ∃ k, LipschitzWith k f) (hc : HasCompactSupport f) :
    (∀ t > 0, Integrable (fun x => ((∫ y, kernel t x y * f y) - f x)^2) volume) ∧
    Tendsto (fun t => ∫ x, ((∫ y, kernel t x y * f y) - f x)^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hk⟩ := hl
  exact heat_strong (hk.continuous.memLp_of_hasCompactSupport hc)

end LiYau.Interval
