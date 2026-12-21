/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelPair

/-! # Strong continuity and bounds for integral versions of the heat flow -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet.Kernel
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ} (K : h.Kernel p)
  {f : X → ℝ} {M t s : ℝ}

theorem mem_compact [IsFiniteMeasureOnCompacts μ] (a : Measurable f)
    (b : ∃ M, ∀ x, |f x| ≤ M) (c : HasCompactSupport f) : MemLp f 2 μ := by
  obtain ⟨M,j⟩ := b
  have i : MemLp ((tsupport f).indicator fun _ => M) 2 μ :=
    memLp_indicator_const 2 (isClosed_tsupport f).measurableSet.nullMeasurableSet M
      (Or.inr c.measure_lt_top.ne)
  apply i.of_le a.aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (j x).trans (le_abs_self M)
  rw [image_eq_zero_of_notMem_tsupport hx,indicator_of_notMem hx]

omit [MetricSpace X] [BorelSpace X] in
theorem mem_sq_lintegral (a : Measurable f)
    (b : (∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ) < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq a.aestronglyMeasurable).mpr
    ⟨(a.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr b⟩

include K in
theorem pair_version (a : MemLp f 2 μ) (ht : 0 < t) :
    ⇑(h.heat t (a.toLp f)) =ᵐ[μ] fun x => ∫ y, p t x y * f y ∂μ :=
  (K.heat_version ht _).trans (Eventually.of_forall fun x => (K.pair_eq ht x a.coeFn_toLp).symm)

include K

theorem pair_form (a : MemLp f 2 μ) (ht : 0 < t) :
    ∃ u : F, ⇑(D.j u) =ᵐ[μ] fun x => ∫ y, p t x y * f y ∂μ := by
  refine ⟨h.heatLift (a.toLp _) t,?_⟩
  rw [h.j_heatLift _ ht]
  exact K.pair_version a ht

theorem pair_L2_zero (a : MemLp f 2 μ) :
    Tendsto (fun r => eLpNorm (fun x => (∫ y, p r x y * f y ∂μ) - f x) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
  have H := ((h.heat_continuous (a.toLp f)).tendsto 0).edist (tendsto_const_nhds (x := a.toLp f))
  rw [h.heat_zero,edist_self] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((K.pair_version a hr).sub a.coeFn_toLp)

theorem pair_L2_cont (a : MemLp f 2 μ) (ht : 0 < t) :
    Tendsto (fun r => eLpNorm (fun x => (∫ y, p r x y * f y ∂μ) -
      ∫ y, p t x y * f y ∂μ) 2 μ) (𝓝 t) (𝓝 0) := by
  have H := ((h.heat_continuous (a.toLp f)).tendsto t).edist
    (tendsto_const_nhds (x := h.heat t (a.toLp f)))
  rw [edist_self] at H
  apply H.congr'
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((K.pair_version a hr).sub (K.pair_version a ht))

variable [μ.IsOpenPosMeasure] [SigmaFinite μ]

theorem pair_bound (a : MemLp f 2 μ) (b : ∀ x, |f x| ≤ M) (ht : 0 < t) (x : X) :
    |∫ y, p t x y * f y ∂μ| ≤ M := by
  have i := (K.mem ht x).integrable_mul a
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono i.abs ((K.integrable ht x).mul_const M) (by
    intro y
    simp only [Pi.mul_apply,abs_mul,abs_of_pos (K.pos _ ht x y)]
    exact mul_le_mul_of_nonneg_left (b y) (K.pos _ ht x y).le))
  rw [integral_mul_const]
  exact mul_le_of_le_one_left ((abs_nonneg _).trans (b x)) (K.mass_le_one ht x)

end
end LiYau.FormData.IsDirichlet.Kernel
