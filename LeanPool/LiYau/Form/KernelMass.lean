/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelTime
public import LeanPool.LiYau.Form.Markov
public import LeanPool.LiYau.HeatKernel

/-! # Kernel mass and construction of the abstract heat-kernel interface -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}

namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

variable [μ.IsOpenPosMeasure]

theorem subMarkov_pointwise {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) (x : X) :
    inner ℝ f (K.row t x) ∈ Icc (0:ℝ) 1 := by
  have a : ∀ᵐ y ∂μ, inner ℝ f (K.row t y) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [K.heat_version ht f,h.heat_subMarkov ht.le f hf] with y he hy
    rw [← he]
    exact hy
  have c : Continuous (fun y => inner ℝ f (K.row t y)) :=
    continuous_const.inner (K.row_continuous ht)
  exact closure_minimal (Subset.rfl) (isClosed_Icc.preimage c) (Measure.dense_of_ae a x)

include K in
theorem finite_mass_bound {t : ℝ} (ht : 0 < t) (x : X) {S : Set X}
    (hs : MeasurableSet S) (hm : μ S ≠ ⊤) : (∫ y in S, p t x y ∂μ) ≤ 1 := by
  let f := indicatorConstLp 2 hs hm (1 : ℝ)
  have e : ⇑f =ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have a := K.subMarkov_pointwise ht f (by
    filter_upwards [e] with y hy
    rw [hy]
    by_cases h : y ∈ S <;> simp [h]) x
  have b : (∫ y in S, p t x y ∂μ) = inner ℝ f (K.row t x) := by
    rw [← integral_indicator hs,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e,K.row_ae ht x] with y hy hz
    rw [hy,hz]
    by_cases h : y ∈ S <;> simp [h,RCLike.inner_apply]
  exact b.le.trans a.2

variable [SigmaFinite μ]

include K in
theorem mass_lintegral {t : ℝ} (ht : 0 < t) (x : X) :
    (∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) ≤ 1 := by
  let ν := μ.withDensity (fun y => ENNReal.ofReal (p t x y))
  have a := tendsto_measure_iUnion_atTop (μ := ν) (monotone_spanningSets μ)
  rw [iUnion_spanningSets] at a
  change Tendsto _ _ (𝓝 (μ.withDensity _ univ)) at a
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at a
  apply le_of_tendsto' a
  intro n
  let S := spanningSets μ n
  have hs := measurableSet_spanningSets μ n
  have hm := measure_spanningSets_lt_top μ n
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa [S] using hm⟩
  have b : Integrable (p t x) (μ.restrict S) :=
    ((K.mem ht x).restrict (s := S)).integrable (by norm_num)
  change μ.withDensity _ S ≤ 1
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal b
    (Eventually.of_forall fun y => (K.pos _ ht x y).le)]
  exact (ENNReal.ofReal_le_ofReal (K.finite_mass_bound ht x hs hm.ne)).trans (by simp)

include K in
theorem integrable {t : ℝ} (ht : 0 < t) (x : X) : Integrable (p t x) μ :=
  ⟨(K.mem ht x).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (K.pos _ ht x y).le)).mpr
      ((K.mass_lintegral ht x).trans_lt (by simp))⟩

include K in
theorem mass_le_one {t : ℝ} (ht : 0 < t) (x : X) : (∫ y, p t x y ∂μ) ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (K.pos _ ht x y).le)
    (K.mem ht x).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using K.mass_lintegral ht x)


/-- The interface asks for symmetry at every real time, so use zero outside
the positive time axis. The abstract energy data are supplied separately. -/
def toHeatKernelSpace (G : EnergyStructure X) [SigmaFinite G.μ]
    {D' : FormData G.μ F} {h' : D'.IsDirichlet} (k : h'.Kernel p)
    (hb : ∀ (x : X) (r : ℝ), G.μ (Metric.ball x r) < ⊤) : HeatKernelSpace X where
  toEnergyStructure := G
  p t x y := if 0 < t then p t x y else 0
  p' t x y := iteratedDeriv 1 (fun s => p s x y) t
  pos t ht x y := by simpa [ht] using k.pos t ht x y
  symm t x y := by
    by_cases ht : 0 < t
    · simp [ht,k.symm t ht x y]
    simp [ht]
  cont := by
    apply (k.point_joint 0).congr
    intro q hq
    have ht : 0 < q.1 := hq.1
    simp [ht]
  cont' := k.point_joint 1
  hasDerivAt t ht x y := by
    have e := k.point_deriv 0 ht x y
    simp only [iteratedDeriv_zero] at e
    apply e.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact ite_eq_left hs
  integrable t ht x := by
    let : G.μ.IsOpenPosMeasure := G.isOpenPosMeasure
    simpa [ht] using k.integrable ht x
  semigroup s hs t ht x y := by
    simp only [ite_eq_left hs,ite_eq_left ht,ite_eq_left (add_pos hs ht)]
    exact k.ck _ hs _ ht _ _
  sq_integrable t ht x := by simpa [ht] using k.square ht x
  measure_ball_lt_top := hb

end Kernel
end
end LiYau.FormData.IsDirichlet
