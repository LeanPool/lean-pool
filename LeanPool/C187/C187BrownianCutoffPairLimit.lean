/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PathJointMeasurable

/-! The signed cutoff limit after integration against an integrable spatial test. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L

private theorem neg_cutoff_le_absolute_pair {U V : X → ℝ}
    (hU₀ : ∀ x, 0 ≤ U x) (g : ℝ) (n : ℕ) (x : X) :
    -signedTrapPairCutoff U V g n x ≤ |g| * |V x| := by
  change -(min (U x) (n : ℝ) + g * (if |V x| ≤ (n : ℝ) then V x else 0)) ≤
    |g| * |V x|
  have htrap : 0 ≤ min (U x) (n : ℝ) := le_min (hU₀ x) (Nat.cast_nonneg n)
  have hpair : -(g * V x) ≤ |g| * |V x| := by
    simpa only [abs_neg, abs_mul] using le_abs_self (-(g * V x))
  split
  · linarith only [htrap, hpair]
  · rw [mul_zero, add_zero]
    exact (neg_nonpos.mpr htrap).trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The original Kato occupation controls every signed cutoff with one bound
at each time, uniform in both the cutoff index and the starting configuration. -/
theorem norm_continuousConfigBrownianFeynmanKacValue_cutoff_uniform
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F : X → ℝ} (hU : Measurable U) (hU₀ : ∀ x, 0 ≤ U x)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (g : ℝ) :
    ∃ r > 0, ∀ T ≥ 0, ∀ (a : X) (n : ℕ),
      ‖continuousConfigBrownianFeynmanKacValue a T
        (signedTrapPairCutoff U (pairPotential w) g n) F‖ ≤
        (2 * Real.exp (r * T)) * M := by
  obtain ⟨r, hr, hmass⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato |g| (abs_nonneg g)
  refine ⟨r, hr, fun T hT a n => ?_⟩
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  let B (ω : Ω) (s : ℝ) := continuousConfigBrownian a s.toNNReal ω
  let P (x : X) := |g| * |pairPotential w x|
  let A (ω : Ω) := ∫⁻ s, ENNReal.ofReal (P (B ω s)) ∂ν
  let G (ω : Ω) := Real.exp (A ω).toReal
  let W := signedTrapPairCutoff U (pairPotential w) g n
  have hpair := measurable_pairPotential (L := L) hw
  have hW : Measurable W := measurable_signedTrapPairCutoff hU hpair g n
  have hP : Measurable P := ((continuous_abs.measurable.comp hpair).const_mul |g|)
  have hB : Measurable (fun z : Ω × ℝ => B z.1 z.2) :=
    (measurable_continuousConfigBrownian a).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hA : Measurable A := (hP.ennreal_ofReal.comp hB).lintegral_prod_right'
  have hG : Measurable G := Real.continuous_exp.measurable.comp hA.ennreal_toReal
  have hm := hmass T hT a
  have hmass₂ : (∫⁻ ω, ENNReal.ofReal (G ω) ∂μB) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (r * T)) := hm.2
  have hGi : Integrable G μB := by
    apply (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable
      (ae_of_all μB fun _ => Real.exp_nonneg _)).1
    exact (hmass₂.trans_lt (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top).lt_top).ne
  have hGmass : (∫ ω, G ω ∂μB) ≤ 2 * Real.exp (r * T) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all μB fun _ => Real.exp_nonneg _),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact hmass₂
  have hP₀ (x : X) : 0 ≤ P x := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  unfold continuousConfigBrownianFeynmanKacValue
  calc
    _ ≤ ∫ ω, G ω * M ∂μB := by
      apply norm_integral_le_of_norm_le (hGi.mul_const M)
      filter_upwards [hm.1] with ω hω
      have hBc : Continuous (B ω) :=
        (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
      have hPi : Integrable (fun s => P (B ω s)) ν :=
        (lintegral_ofReal_ne_top_iff_integrable (hP.comp hBc.measurable).aestronglyMeasurable
          (ae_of_all ν fun s => hP₀ (B ω s))).1 hω
      have hWi : Integrable (fun s => W (B ω s)) ν := by
        let b := (n : ℝ) + |g| * (n : ℝ)
        have hbi : Integrable (fun _ : ℝ => b) ν :=
          integrableOn_const (μ := volume) (s := Icc 0 T) measure_Icc_lt_top.ne
        exact hbi.mono' (hW.comp hBc.measurable).aestronglyMeasurable
          (ae_of_all ν fun s => norm_signedTrapPairCutoff_le_index g hU₀ n (B ω s))
      have hneg : -continuousConfigBrownianAction a T W ω ≤ (A ω).toReal := by
        unfold continuousConfigBrownianAction
        rw [← integral_neg]
        calc
          _ ≤ ∫ s, P (B ω s) ∂ν :=
            integral_mono hWi.neg hPi
              (fun s => neg_cutoff_le_absolute_pair hU₀ g n (B ω s))
          _ = _ := integral_eq_lintegral_of_nonneg_ae
            (ae_of_all ν fun s => hP₀ (B ω s)) hPi.aestronglyMeasurable
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (Real.exp_le_exp_of_le hneg) (hM _) (norm_nonneg _) (Real.exp_nonneg _)
    _ = (∫ ω, G ω ∂μB) * M := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hGmass hM₀

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue signedTrapPairCutoff
    pairPotential in
/-- At every fixed nonnegative time, the literal signed cutoff expectations
converge after pairing with any integrable spatial test. -/
theorem tendsto_continuousConfigBrownianFeynmanKacValue_cutoff_pair
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F ψ : X → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x)
    (hF : Measurable F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hψ : Integrable ψ)
    (g T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ a, ψ a * continuousConfigBrownianFeynmanKacValue a T
      (signedTrapPairCutoff U (pairPotential w) g n) F) atTop
      (𝓝 (∫ a, ψ a * continuousConfigBrownianFeynmanKacValue a T
        (fun x => U x + g * pairPotential w x) F)) := by
  obtain ⟨r, _, hb⟩ := norm_continuousConfigBrownianFeynmanKacValue_cutoff_uniform
    hw hKato hU.measurable hU₀ hM g
  let C := (2 * Real.exp (r * T)) * M
  apply tendsto_integral_of_dominated_convergence (fun a => ‖ψ a‖ * C)
  · intro n
    let W : X → ℝ := signedTrapPairCutoff U (pairPotential w) g n
    have hW : Measurable W := measurable_signedTrapPairCutoff hU.measurable
      (measurable_pairPotential hw) g n
    have hj := measurable_brownianFeynmanKacValue_start_time (L := L) (W := W) (F := F) hW hF
    have hprod : Measurable (fun a : X => (a,T)) := measurable_id.prodMk measurable_const
    have hs : Measurable (fun a : X => continuousConfigBrownianFeynmanKacValue a T W F) :=
      hj.comp hprod
    exact hψ.aestronglyMeasurable.mul hs.aestronglyMeasurable
  · exact hψ.norm.mul_const C
  · intro n
    refine ae_of_all _ fun a => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb T hT a n) (norm_nonneg _)
  · exact ae_of_all _ fun a => tendsto_const_nhds.mul
      (tendsto_continuousConfigBrownianFeynmanKacValue_cutoff
        hw hKato hU hU₀ hF hM g T hT a)

end C187.PassB
