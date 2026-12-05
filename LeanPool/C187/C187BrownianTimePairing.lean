/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PathJointMeasurable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Time–space pairing and Laplace exchange for bounded physical path cutoffs. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace C187.PassB

section Pairing

variable {E : Type*} [MeasurableSpace E] {m : Measure E}

/-- The weighted spatial pairing can be exchanged with the time Laplace integral
above the exponential rate. The same domination proves absolute integrability. -/
theorem integrableOn_and_laplace_weightedPair [SFinite m]
    {K : E → ℝ → ℝ} (hK : Measurable (uncurry K)) {ψ : E → ℝ} (hψ : Integrable ψ m)
    {A B q : ℝ} (hq : B < q)
    (hbound : ∀ x t, 0 ≤ t → ‖K x t‖ ≤ A * Real.exp (B * t)) :
    IntegrableOn (fun t => Real.exp (-q * t) * (∫ x, ψ x * K x t ∂m)) (Ici 0) ∧
      (∫ x, ψ x * (∫ t in Ici (0 : ℝ), Real.exp (-q * t) * K x t) ∂m) =
        ∫ t in Ici (0 : ℝ), Real.exp (-q * t) * (∫ x, ψ x * K x t ∂m) := by
  let ν : Measure ℝ := volume.restrict (Ici 0)
  let f (x : E) (t : ℝ) := ψ x * (Real.exp (-q * t) * K x t)
  have hE : Integrable (fun t => Real.exp ((B - q) * t)) ν := by
    change IntegrableOn (fun t : ℝ => Real.exp ((B - q) * t)) (Ici (0 : ℝ))
    unfold IntegrableOn
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact integrableOn_exp_mul_Ioi (sub_neg.mpr hq) 0
  have hF : AEStronglyMeasurable (uncurry f) (m.prod ν) := by
    exact hψ.aestronglyMeasurable.comp_fst.mul
      (((measurable_snd.const_mul (-q)).exp.mul hK).aestronglyMeasurable)
  have hpos : ∀ᵐ p ∂m.prod ν, (0 : ℝ) ≤ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const measurable_snd)).2
    exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ici
  have hI : Integrable (uncurry f) (m.prod ν) := by
    refine ((hψ.norm.mul_const A).mul_prod hE).mono' hF ?_
    filter_upwards [hpos] with p hp
    change ‖ψ p.1 * (Real.exp (-q * p.2) * K p.1 p.2)‖ ≤
      ‖ψ p.1‖ * A * Real.exp ((B - q) * p.2)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ ‖ψ p.1‖ * (Real.exp (-q * p.2) * (A * Real.exp (B * p.2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbound _ _ hp) (Real.exp_nonneg _)) (norm_nonneg _)
      _ = _ := by
        rw [sub_mul, sub_eq_add_neg, Real.exp_add, ← neg_mul]
        ring
  have hright (t : ℝ) : (∫ x, f x t ∂m) =
      Real.exp (-q * t) * (∫ x, ψ x * K x t ∂m) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ x * (Real.exp (-q * t) * K x t) = _
      ring
  constructor
  · change Integrable _ ν
    simpa only [uncurry, hright] using hI.integral_prod_right
  · change (∫ x, ψ x * (∫ t, Real.exp (-q * t) * K x t ∂ν) ∂m) =
      ∫ t, Real.exp (-q * t) * (∫ x, ψ x * K x t ∂m) ∂ν
    calc
      _ = ∫ x, ∫ t, f x t ∂ν ∂m := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => (integral_const_mul _ _).symm
      _ = ∫ t, ∫ x, f x t ∂m ∂ν := integral_integral_swap hI
      _ = _ := integral_congr_ae (ae_of_all _ hright)

/-- Pointwise time continuity under a spatially uniform exponential bound gives
continuity of the paired curve even at the initial right endpoint. -/
theorem continuousOn_weightedPair
    {K : E → ℝ → ℝ} (hK : Measurable (uncurry K)) {ψ : E → ℝ} (hψ : Integrable ψ m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ x t, 0 ≤ t → ‖K x t‖ ≤ A * Real.exp (B * t))
    (hcont : ∀ x, ContinuousOn (K x) (Ici 0)) :
    ContinuousOn (fun t => ∫ x, ψ x * K x t ∂m) (Ici (0 : ℝ)) := by
  intro t ht
  change Tendsto (fun s => ∫ x, ψ x * K x s ∂m) (𝓝[Ici 0] t)
    (𝓝 (∫ x, ψ x * K x t ∂m))
  let C := A * Real.exp (B * (t + 1))
  have hNear : Iio (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖ * C)
  · exact Eventually.of_forall fun s => hψ.aestronglyMeasurable.mul
      ((hK.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin, hNear] with s hs hs'
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((hbound x s hs).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hs') hB)) hA
  · exact hψ.norm.mul_const C
  · exact ae_of_all _ fun x => tendsto_const_nhds.mul (hcont x t ht)

end Pairing

section Path

variable {L : ℕ}
local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L

private theorem norm_boundedPathIntegrand {W F : X → ℝ}
    {A B : ℝ} (hWbound : ∀ x, ‖W x‖ ≤ B) (hFbound : ∀ x, ‖F x‖ ≤ A)
    (a : X) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-continuousConfigBrownianAction a t W ω) *
      F (continuousConfigBrownian a t.toNNReal ω)‖ ≤ A * Real.exp (B * t) := by
  have hnorm : ‖continuousConfigBrownianAction a t W ω‖ ≤ B * t := by
    unfold continuousConfigBrownianAction
    have hle := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Icc 0 t) measure_Icc_lt_top
      (f := fun s => W (continuousConfigBrownian a s.toNNReal ω)) (fun s _ => hWbound _)
    simpa only [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht] using hle
  have hneg : -continuousConfigBrownianAction a t W ω ≤ B * t := by
    refine le_trans ?_ hnorm
    rw [Real.norm_eq_abs]
    exact neg_le_abs _
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm A]
  exact mul_le_mul (Real.exp_le_exp.mpr hneg) (hFbound _) (norm_nonneg _) (Real.exp_nonneg _)

/-- The native bounded-potential expectation has the required exponential envelope. -/
theorem norm_boundedBrownianFeynmanKacValue {W F : X → ℝ}
    {A B : ℝ} (hWbound : ∀ x, ‖W x‖ ≤ B) (hFbound : ∀ x, ‖F x‖ ≤ A)
    (a : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖continuousConfigBrownianFeynmanKacValue a t W F‖ ≤ A * Real.exp (B * t) := by
  unfold continuousConfigBrownianFeynmanKacValue
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := μB)
      (ae_of_all μB fun ω => norm_boundedPathIntegrand hWbound hFbound a ω ht))

/-- On a fixed physical path the primitive of a bounded measurable potential is
continuous. Dominating the terminal factor proves continuity of its expectation. -/
theorem continuousOn_boundedBrownianFeynmanKacValue {W F : X → ℝ}
    {A B : ℝ} (hB : 0 ≤ B) (hW : Measurable W) (hWbound : ∀ x, ‖W x‖ ≤ B)
    (hF : Continuous F) (hFbound : ∀ x, ‖F x‖ ≤ A) (a : X) :
    ContinuousOn (fun t => continuousConfigBrownianFeynmanKacValue a t W F) (Ici 0) := by
  intro t ht
  let T := t + 1
  let P (s : ℝ) (ω : Ω) := Real.exp (-continuousConfigBrownianAction a s W ω) *
    F (continuousConfigBrownian a s.toNNReal ω)
  have hT : t < T := by dsimp [T]; linarith
  have hNear : Iio T ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
  have hIcc : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] t := by
    filter_upwards [self_mem_nhdsWithin, hNear] with s hs hs'
    exact ⟨hs, le_of_lt hs'⟩
  change Tendsto (fun s => ∫ ω, P s ω ∂μB) (𝓝[Ici 0] t) (𝓝 (∫ ω, P t ω ∂μB))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A * Real.exp (B * T))
  · refine Eventually.of_forall fun s => ?_
    let param (ω : Ω) := ((a, s), ω)
    have hparam : Measurable param :=
      (measurable_const : Measurable (fun _ : Ω => (a, s))).prodMk measurable_id
    exact (((measurable_brownianAction_start_time hW).comp hparam).neg.exp.mul
      (hF.measurable.comp (measurable_configPath_start_time.comp hparam))).aestronglyMeasurable
  · filter_upwards [hIcc] with s hs
    refine ae_of_all _ fun ω => (norm_boundedPathIntegrand hWbound hFbound a ω hs.1).trans ?_
    have hA : 0 ≤ A := (norm_nonneg (F a)).trans (hFbound a)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB)) hA
  · exact integrable_const _
  · refine ae_of_all _ fun ω => ?_
    let Bpath (s : ℝ) := continuousConfigBrownian a s.toNNReal ω
    have hBpath : Continuous Bpath :=
      (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
    have hi : IntegrableOn (fun s => W (Bpath s)) (Icc 0 T) := by
      exact (integrableOn_const (C := B) (μ := volume) (s := Icc 0 T)
        (measure_Icc_lt_top).ne).mono' (hW.comp hBpath.measurable).aestronglyMeasurable
        (ae_of_all _ fun s => hWbound _)
    have hAct : ContinuousOn (fun s => continuousConfigBrownianAction a s W ω) (Icc 0 T) :=
      intervalIntegral.continuousOn_primitive_Icc hi
    have hP : ContinuousOn (fun s => P s ω) (Icc 0 T) :=
      (Real.continuous_exp.comp_continuousOn' hAct.neg).mul
        (hF.comp hBpath).continuousOn
    exact (hP t ⟨ht, hT.le⟩).mono_left (nhdsWithin_le_of_mem hIcc)

/-- Scalar Laplace transform of the exact spatial pairing with the literal
bounded-cutoff path action, including continuity at the initial right endpoint. -/
theorem boundedBrownian_timePairing {W F ψ : X → ℝ}
    {A B q : ℝ} (hW : Measurable W) (hWbound : ∀ x, ‖W x‖ ≤ B)
    (hF : Continuous F) (hFbound : ∀ x, ‖F x‖ ≤ A) (hψ : Integrable ψ)
    (hq : B < q) :
    let P := fun t => ∫ x, ψ x * continuousConfigBrownianFeynmanKacValue x t W F
    ContinuousOn P (Ici 0) ∧
      IntegrableOn (fun t => Real.exp (-q * t) * P t) (Ici 0) ∧
      (∫ x, ψ x * (∫ t in Ici (0 : ℝ), Real.exp (-q * t) *
        continuousConfigBrownianFeynmanKacValue x t W F)) =
          ∫ t in Ici (0 : ℝ), Real.exp (-q * t) * P t := by
  have hA : 0 ≤ A := (norm_nonneg (F 0)).trans (hFbound 0)
  have hB : 0 ≤ B := (norm_nonneg (W 0)).trans (hWbound 0)
  have hjoint := measurable_brownianFeynmanKacValue_start_time hW hF.measurable
  have hbound (a : X) (t : ℝ) (ht : 0 ≤ t) :=
    norm_boundedBrownianFeynmanKacValue hWbound hFbound a ht
  exact ⟨continuousOn_weightedPair hjoint hψ hA hB hbound
      (continuousOn_boundedBrownianFeynmanKacValue hB hW hWbound hF hFbound),
    integrableOn_and_laplace_weightedPair hjoint hψ hq hbound⟩

end Path
end C187.PassB
