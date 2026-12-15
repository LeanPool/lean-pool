/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerPositiveTimeEnvelope
public import LeanPool.C187.C187KatoSmoothApproximation

/-! On a finite time window bounded away from zero, the literal rough
Mehler response of the mollification error vanishes uniformly on each
compact displacement set. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

open Mehler

theorem tendsto_uniform_absolute_response_middle_time
    {ι : Type*} {l : Filter ι} (d : ι → KatoPlane → ℝ) (hm : ∀ i, Measurable (d i))
    (hGauss : ∀ S > (0 : ℝ),
      Tendsto (fun i => pairHeatAverage (d i) S 0) l (𝓝 0))
    (k : ℕ) {ωx ωy δ ε T : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 ≤ δ) (hε : 0 < ε)
    {K : Set KatoPlane} (hK : IsCompact K) :
    Tendsto (fun i => ⨆ a : K,
      ∫⁻ t in Ioc ε T, absoluteMehlerResponseIntegrand ωx ωy δ k (d i) t a) l (𝓝 0) := by
  obtain ⟨L, hL⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨S, hS, C, hC, hEnv⟩ :=
    mehler_mixed_derivative_compact_gaussian_envelope k hx hy hε L
  let A : ℝ≥0∞ := ENNReal.ofReal ((2*ωx)⁻¹ ^ k) * C
  let γ : ℝ≥0∞ := volume (Ioc ε T) * A
  have hγ : γ ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne
  have hLim : Tendsto (fun i => γ * pairHeatAverage (d i) S 0) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := γ) (hGauss S hS) (Or.inr hγ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ => bot_le)
  intro i
  apply iSup_le
  intro a
  have hA (t : ℝ) (ht : t ∈ Ioc ε T) :
      absoluteMehlerResponseIntegrand ωx ωy δ k (d i) t a ≤ A * pairHeatAverage (d i) S 0 := by
    have ht₀ : 0 < t := hε.trans ht.1
    have hW : Real.exp (-δ*t) * scale ωx t^k ≤ (2*ωx)⁻¹^k := by
      have hExp : Real.exp (-δ*t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ht₀.le)
      have hSc : scale ωx t ≤ (2*ωx)⁻¹ := by
        unfold scale
        rw [← one_div]
        exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)
      exact (mul_le_of_le_one_left (pow_nonneg (scale_pos hx ht₀).le _) hExp).trans
        (pow_le_pow_left₀ (scale_pos hx ht₀).le hSc _)
    have hM : Measurable (fun q : KatoPlane => relativeHeat S (-q) * ENNReal.ofReal |d i q|) := by
      have hd := hm i
      unfold relativeHeat
      fun_prop
    simp only [absoluteMehlerResponseIntegrand, pairHeatAverage, zero_sub]
    rw [← lintegral_const_mul A hM]
    refine lintegral_mono (fun p => ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (scale_pos hx ht₀).le _))]
    calc
      _ ≤ (ENNReal.ofReal ((2*ωx)⁻¹^k) * (C * relativeHeat S (-p))) * ENNReal.ofReal |d i p| :=
        mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal hW)
          (hEnv t ht.1.le a p (hL (mem_image_of_mem norm a.property)))) _
      _ = _ := by dsimp [A]; ac_rfl
  calc
    _ ≤ ∫⁻ _ in Ioc ε T, A * pairHeatAverage (d i) S 0 :=
      setLIntegral_mono' measurableSet_Ioc hA
    _ = _ := by rw [setLIntegral_const]; dsimp only [γ]; ac_rfl

theorem katoMollification_absolute_response_middle_time
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ℕ) {ωx ωy δ ε T : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 ≤ δ) (hε : 0 < ε)
    {K : Set KatoPlane} (hK : IsCompact K) :
    Tendsto (fun n => ⨆ a : K, ∫⁻ t in Ioc ε T,
      absoluteMehlerResponseIntegrand ωx ωy δ k (fun x => katoMollification w n x - w x) t a)
      atTop (𝓝 0) :=
  tendsto_uniform_absolute_response_middle_time _
    (fun n => (measurable_probabilityTranslateAverage (katoBumpMeasure n) hw).sub hw)
    (fun _ hS => katoMollification_gaussian_L1 hw hKato hS) k hx hy hδ hε hK

end C187.PassB
