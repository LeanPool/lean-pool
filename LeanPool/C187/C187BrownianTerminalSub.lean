/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianPathL2

/-! Subtraction of real L² terminals for the native Feynman–Kac expectation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L
local notation "μX" => (volume : Measure X)

/-- The weighted endpoint terminal is integrable at each positive-time start. -/
theorem integrable_continuousConfigBrownianFeynmanKac_terminal
    {T : ℝ} (hT : 0 < T) (a : X) {V F : X → ℝ} (hV : Measurable V)
    (hF₂ : MemLp F 2 μX)
    (hweight : (∫⁻ ω, ENNReal.ofReal
      ((Real.exp (-continuousConfigBrownianAction a T V ω)) ^ 2) ∂μB) ≠ ∞) :
    Integrable (fun ω => Real.exp (-continuousConfigBrownianAction a T V ω) *
      F (continuousConfigBrownian a T.toNNReal ω)) μB := by
  let W (ω : Ω) := Real.exp (-continuousConfigBrownianAction a T V ω)
  let E := continuousConfigBrownian a T.toNNReal
  have hE : Measurable E :=
    (measurable_continuousConfigBrownian a).comp (measurable_const.prodMk measurable_id)
  have hJoint : Measurable (fun p : Ω × ℝ => continuousConfigBrownian a p.2.toNNReal p.1) :=
    (measurable_continuousConfigBrownian a).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hAction : Measurable (continuousConfigBrownianAction a T V) :=
    (hV.comp hJoint).stronglyMeasurable.integral_prod_right'.measurable
  have hWm : Measurable W := Real.continuous_exp.measurable.comp hAction.neg
  have hW₂ : MemLp W 2 μB := by
    apply (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).2
    exact (lintegral_ofReal_ne_top_iff_integrable (hWm.pow_const (2 : ℕ)).aestronglyMeasurable
      (ae_of_all μB fun ω => sq_nonneg (W ω))).1 hweight
  have hY₂ : MemLp (fun ω => F (E ω)) 2 μB :=
    (hF₂.of_measure_le_smul ENNReal.ofReal_ne_top
      (continuousConfigBrownian_endpoint_le_peak hT a)).comp_of_map hE.aemeasurable
  exact hW₂.integrable_mul hY₂

/-- At each positive time the exact path value preserves subtraction on real L² terminals. -/
theorem continuousConfigBrownianFeynmanKacValue_sub_terminal
    {T : ℝ} (hT : 0 < T) (a : X) {V F G : X → ℝ} (hV : Measurable V)
    (hF₂ : MemLp F 2 μX) (hG₂ : MemLp G 2 μX)
    (hweight : (∫⁻ ω, ENNReal.ofReal
      ((Real.exp (-continuousConfigBrownianAction a T V ω)) ^ 2) ∂μB) ≠ ∞) :
    continuousConfigBrownianFeynmanKacValue a T V (F - G) =
      continuousConfigBrownianFeynmanKacValue a T V F -
        continuousConfigBrownianFeynmanKacValue a T V G := by
  have hFi := integrable_continuousConfigBrownianFeynmanKac_terminal hT a hV hF₂ hweight
  have hGi := integrable_continuousConfigBrownianFeynmanKac_terminal hT a hV hG₂ hweight
  simp_rw [continuousConfigBrownianFeynmanKacValue, Pi.sub_apply, mul_sub]
  exact integral_sub hFi hGi

/-- The original trap and signed all-pair Kato action meet the native second-moment premise. -/
theorem continuousConfigBrownianFeynmanKacValue_sub_physical_terminal
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F G : X → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x) (g : ℝ)
    {T : ℝ} (hT : 0 < T) (a : X) (hF₂ : MemLp F 2 μX) (hG₂ : MemLp G 2 μX) :
    let V := fun x => U x + g * pairPotential w x
    continuousConfigBrownianFeynmanKacValue a T V (F - G) =
      continuousConfigBrownianFeynmanKacValue a T V F -
        continuousConfigBrownianFeynmanKacValue a T V G := by
  intro V
  obtain ⟨_, _, hmass⟩ := continuousConfigBrownianFeynmanKac_sqMoment hw hKato hU hU₀ g
  exact continuousConfigBrownianFeynmanKacValue_sub_terminal hT a
    (hU.measurable.add ((measurable_pairPotential hw).const_mul g)) hF₂ hG₂
    (((hmass T hT.le a).trans_lt ENNReal.ofReal_lt_top).ne)

end C187.PassB
