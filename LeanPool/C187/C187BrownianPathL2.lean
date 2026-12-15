/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit
public import LeanPool.C187.C187BrownianEndpointBound
public import Mathlib.MeasureTheory.Function.L2Space

/-! The spatial L² estimate for the signed physical Brownian expectation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L
local notation "μX" => (volume : Measure X)

attribute [local irreducible] configFreeDensity in
private theorem measurable_fixedFreeDensity (T : ℝ) :
    Measurable (fun z : X × X => configFreeDensity (L := L) T z.1 z.2) := by
  have hm : Measurable (fun z : ℝ × X × X => configFreeDensity z.1 z.2.1 z.2.2) :=
    measurable_configFreeDensity L
  have hp : Measurable (fun z : X × X => (T, z)) :=
    measurable_const.prodMk measurable_id
  exact hm.comp hp

private theorem configFreeDensity_mass {T : ℝ} (hT : 0 < T) (a : X) :
    (∫⁻ y, configFreeDensity T a y ∂μX) = 1 := by
  have h := MeasureTheory.withDensity_apply (μ := μX) (configFreeDensity T a)
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set X))
  rw [Measure.restrict_univ, ← configFreeLaw_eq_density a hT, measure_univ] at h
  exact h.symm

attribute [local irreducible] configFreeDensity in
private theorem lintegral_configEndpoint_eq_density {T : ℝ} (hT : 0 < T)
    (G : X → ℝ≥0∞) (hG : Measurable G) (a : X) :
    (∫⁻ ω, G (continuousConfigBrownian a T.toNNReal ω) ∂μB) =
      ∫⁻ y, configFreeDensity T a y * G y ∂μX := by
  rw [(continuousConfigBrownian_hasDensity a hT).lintegral_comp hG.aemeasurable]
  have hd : Measurable (configFreeDensity T a) :=
    (measurable_fixedFreeDensity T).comp (measurable_const.prodMk measurable_id)
  simpa only [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul μX hd hG

attribute [local irreducible] configFreeDensity in
/-- Spatial Lebesgue measure is preserved by the exact free endpoint transition. -/
theorem lintegral_configEndpoint_volume {T : ℝ} (hT : 0 < T)
    (G : X → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ a, ∫⁻ ω, G (continuousConfigBrownian a T.toNNReal ω) ∂μB ∂μX) =
      ∫⁻ y, G y ∂μX := by
  simp_rw [lintegral_configEndpoint_eq_density hT G hG]
  have hQ : Measurable (fun z : X × X => configFreeDensity T z.1 z.2 * G z.2) :=
    (measurable_fixedFreeDensity T).mul (hG.comp measurable_snd)
  rw [lintegral_lintegral_swap hQ.aemeasurable]
  apply lintegral_congr
  intro y
  have hd : Measurable (configFreeDensity T y) :=
    (measurable_fixedFreeDensity T).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ a, G y * configFreeDensity T y a ∂μX := by
      apply lintegral_congr
      intro a
      rw [configFreeDensity_symmetric T a y, mul_comm]
    _ = _ := by rw [lintegral_const_mul (G y) hd, configFreeDensity_mass hT, mul_one]

private theorem sq_norm_toLp {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]

/-- Cauchy–Schwarz on the actual path law and mass one in the starting variable.
The only random-weight assumption is its uniform second moment. -/
theorem memLp_continuousConfigBrownianFeynmanKacValue_of_sqMoment
    {T : ℝ} (hT : 0 < T) {V F : X → ℝ} (hV : Measurable V) (hF : Measurable F)
    (hF₂ : MemLp F 2 μX)
    (hstart : Measurable (fun a => continuousConfigBrownianFeynmanKacValue a T V F))
    {C : ℝ} (hC : 0 ≤ C)
    (hweight : ∀ a : X, (∫⁻ ω, ENNReal.ofReal
      ((Real.exp (-continuousConfigBrownianAction a T V ω)) ^ 2) ∂μB) ≤ ENNReal.ofReal C) :
    ∃ hp : MemLp (fun a => continuousConfigBrownianFeynmanKacValue a T V F) 2 μX,
      ‖hp.toLp (fun a => continuousConfigBrownianFeynmanKacValue a T V F)‖ ≤
        Real.sqrt C * ‖hF₂.toLp F‖ := by
  let P (a : X) := continuousConfigBrownianFeynmanKacValue a T V F
  let G (x : X) := ENNReal.ofReal (F x ^ 2)
  have hG : Measurable G := (hF.pow_const (2 : ℕ)).ennreal_ofReal
  have hPoint (a : X) : ENNReal.ofReal (P a ^ 2) ≤ ENNReal.ofReal C *
      (∫⁻ ω, G (continuousConfigBrownian a T.toNNReal ω) ∂μB) := by
    let W (ω : Ω) := Real.exp (-continuousConfigBrownianAction a T V ω)
    let Y (ω : Ω) := F (continuousConfigBrownian a T.toNNReal ω)
    have hBjoint : Measurable (fun p : Ω × ℝ =>
        continuousConfigBrownian a p.2.toNNReal p.1) :=
      (measurable_continuousConfigBrownian a).comp
        (measurable_snd.real_toNNReal.prodMk measurable_fst)
    have hAct : Measurable (continuousConfigBrownianAction a T V) :=
      (hV.comp hBjoint).stronglyMeasurable.integral_prod_right'.measurable
    have hWm : Measurable W := Real.continuous_exp.measurable.comp hAct.neg
    have hWi : MemLp W 2 μB := by
      apply (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).2
      apply (lintegral_ofReal_ne_top_iff_integrable (hWm.pow_const (2 : ℕ)).aestronglyMeasurable
        (ae_of_all μB fun ω => sq_nonneg (W ω))).1
      exact ((hweight a).trans_lt ENNReal.ofReal_lt_top).ne
    have hBa : Measurable (continuousConfigBrownian a T.toNNReal) :=
      (measurable_continuousConfigBrownian a).comp (measurable_const.prodMk measurable_id)
    have hYi : MemLp Y 2 μB :=
      (hF₂.of_measure_le_smul ENNReal.ofReal_ne_top
        (continuousConfigBrownian_endpoint_le_peak hT a)).comp_of_map hBa.aemeasurable
    let A := ∫ ω, W ω ^ 2 ∂μB
    let B := ∫ ω, Y ω ^ 2 ∂μB
    have hA₀ : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hB₀ : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
    have hA : A ≤ C := by
      change (∫ ω, W ω ^ 2 ∂μB) ≤ C
      apply (ENNReal.ofReal_le_ofReal_iff hC).1
      rw [ofReal_integral_eq_lintegral_ofReal hWi.integrable_sq
        (ae_of_all μB fun _ => sq_nonneg _)]
      exact hweight a
    have hB : ENNReal.ofReal B =
        ∫⁻ ω, G (continuousConfigBrownian a T.toNNReal ω) ∂μB :=
      ofReal_integral_eq_lintegral_ofReal hYi.integrable_sq (ae_of_all μB fun _ => sq_nonneg _)
    have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (hTwo.symm ▸ hWi) (hTwo.symm ▸ hYi)
    have hBound : ‖P a‖ ≤ Real.sqrt A * Real.sqrt B := by
      change ‖∫ ω, W ω * Y ω ∂μB‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [A, B, norm_mul, Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs,
        sq_abs] using hHolder
    rw [← hB, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    calc
      P a ^ 2 = ‖P a‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBound 2
      _ = A * B := by rw [mul_pow, Real.sq_sqrt hA₀, Real.sq_sqrt hB₀]
      _ ≤ C * B := mul_le_mul_of_nonneg_right hA hB₀
  have hL : (∫⁻ a, ENNReal.ofReal (P a ^ 2) ∂μX) ≤ ENNReal.ofReal C * ∫⁻ x, G x ∂μX := by
    refine (lintegral_mono hPoint).trans_eq ?_
    have hQ : Measurable (fun z : X × X => configFreeDensity T z.1 z.2 * G z.2) :=
      (measurable_fixedFreeDensity T).mul (hG.comp measurable_snd)
    have hEndpoint : Measurable (fun a : X =>
        ∫⁻ ω, G (continuousConfigBrownian a T.toNNReal ω) ∂μB) := by
      simp_rw [lintegral_configEndpoint_eq_density hT G hG]
      exact hQ.lintegral_prod_right'
    rw [lintegral_const_mul _ hEndpoint, lintegral_configEndpoint_volume hT G hG]
  have hGeq : (∫⁻ x, G x ∂μX) = ENNReal.ofReal (∫ x, F x ^ 2 ∂μX) :=
    (ofReal_integral_eq_lintegral_ofReal hF₂.integrable_sq
      (ae_of_all μX fun _ => sq_nonneg _)).symm
  rw [hGeq, ← ENNReal.ofReal_mul hC] at hL
  have hp : MemLp P 2 μX := by
    apply (memLp_two_iff_integrable_sq hstart.aestronglyMeasurable).2
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hstart.pow_const (2 : ℕ)).aestronglyMeasurable (ae_of_all μX fun x => sq_nonneg (P x))).1
    exact (hL.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hp, ?_⟩
  change ‖hp.toLp P‖ ≤ Real.sqrt C * ‖hF₂.toLp F‖
  calc
    _ ≤ Real.sqrt (C * ‖hF₂.toLp F‖ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_norm_toLp hp, sq_norm_toLp hF₂]
      have h₀ : 0 ≤ C * (∫ x, F x ^ 2 ∂μX) :=
        mul_nonneg hC (integral_nonneg fun x => sq_nonneg (F x))
      apply (ENNReal.ofReal_le_ofReal_iff h₀).1
      rw [ofReal_integral_eq_lintegral_ofReal hp.integrable_sq (ae_of_all μX fun _ => sq_nonneg _)]
      exact hL
    _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

/-- The exact signed Kato Brownian weight has a square moment uniform in the
initial configuration, with its original continuous trap and signed pair sum. -/
theorem continuousConfigBrownianFeynmanKac_sqMoment
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : X → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x) (g : ℝ) :
    ∃ r > 0, ∀ T ≥ 0, ∀ a : X,
      (∫⁻ ω, ENNReal.ofReal ((Real.exp (-continuousConfigBrownianAction a T
        (fun x => U x + g * pairPotential w x) ω)) ^ 2) ∂μB) ≤
        ENNReal.ofReal (2 * Real.exp (r * T)) := by
  let c := 2 * |g|
  have hc : 0 ≤ c := by positivity
  obtain ⟨r, hr, hmass⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato c hc
  obtain ⟨_, _, hfirst⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato 1 (by norm_num)
  refine ⟨r, hr, fun T hT a => ?_⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine (lintegral_mono_ae ?_).trans (hmass T hT a).2
  filter_upwards [(hfirst T hT a).1] with ω hω
  let B (s : ℝ) := continuousConfigBrownian a s.toNNReal ω
  let σ := volume.restrict (Icc (0 : ℝ) T)
  let W (s : ℝ) := c * |pairPotential w (B s)|
  let V (s : ℝ) := U (B s) + g * pairPotential w (B s)
  have hB : Continuous B := (continuous_continuousConfigBrownian a ω).comp
    continuous_real_toNNReal
  have hUi : Integrable (fun s => U (B s)) σ := (hU.comp hB).integrableOn_Icc
  have hPairm : Measurable (fun s => pairPotential w (B s)) :=
    (measurable_pairPotential hw).comp hB.measurable
  have hPairi : Integrable (fun s => pairPotential w (B s)) σ := by
    apply (integrable_norm_iff hPairm.aestronglyMeasurable).1
    apply (lintegral_ofReal_ne_top_iff_integrable hPairm.norm.aestronglyMeasurable
      (ae_of_all σ fun s => norm_nonneg (pairPotential w (B s)))).1
    simpa only [scaledAbsolutePairWeight, one_mul, Real.norm_eq_abs, B, σ] using hω
  have hVi : Integrable V σ := hUi.add (hPairi.const_mul g)
  have hWi : Integrable W σ := by
    simpa only [W, Real.norm_eq_abs] using hPairi.norm.const_mul c
  have hW₀ (s : ℝ) : 0 ≤ W s := mul_nonneg hc (abs_nonneg _)
  apply ENNReal.ofReal_le_ofReal
  rw [pow_two, ← Real.exp_add]
  apply Real.exp_le_exp_of_le
  change -(∫ s, V s ∂σ) + -(∫ s, V s ∂σ) ≤
    (∫⁻ s, ENNReal.ofReal (W s) ∂σ).toReal
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all σ hW₀) hWi.aestronglyMeasurable]
  rw [← two_mul, ← integral_neg, ← integral_const_mul]
  apply integral_mono (hVi.neg.const_mul 2) hWi
  intro s
  have hs : -(g * pairPotential w (B s)) ≤ |g| * |pairPotential w (B s)| := by
    simpa only [abs_neg, abs_mul] using le_abs_self (-(g * pairPotential w (B s)))
  dsimp only [V, W, c]
  rw [mul_assoc]
  have hneg : -(U (B s) + g * pairPotential w (B s)) ≤ |g| * |pairPotential w (B s)| :=
    (neg_le_neg (le_add_of_nonneg_left (hU₀ (B s)))).trans hs
  exact mul_le_mul_of_nonneg_left hneg (by norm_num)

/-- The actual signed path action on a measurable real L² representative is
in L², with norm at most `sqrt (2 * exp (r * T))` times the input L² norm. -/
theorem memLp_continuousConfigBrownianFeynmanKacValue
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : X → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x) (g : ℝ) :
    ∃ r > 0, ∀ (T : ℝ), 0 < T → ∀ (F : X → ℝ), Measurable F →
      ∀ hF₂ : MemLp F 2 μX,
      Measurable (fun a => continuousConfigBrownianFeynmanKacValue a T
        (fun x => U x + g * pairPotential w x) F) →
      ∃ hp : MemLp (fun a => continuousConfigBrownianFeynmanKacValue a T
          (fun x => U x + g * pairPotential w x) F) 2 μX,
        ‖hp.toLp (fun a => continuousConfigBrownianFeynmanKacValue a T
          (fun x => U x + g * pairPotential w x) F)‖ ≤
          Real.sqrt (2 * Real.exp (r * T)) * ‖hF₂.toLp F‖ := by
  obtain ⟨r, hr, hm⟩ := continuousConfigBrownianFeynmanKac_sqMoment hw hKato hU hU₀ g
  refine ⟨r, hr, fun T hT F hF hF₂ hs => ?_⟩
  exact memLp_continuousConfigBrownianFeynmanKacValue_of_sqMoment hT
    (hU.measurable.add ((measurable_pairPotential hw).const_mul g)) hF hF₂ hs
    (by positivity) (hm T hT.le)

end C187.PassB
