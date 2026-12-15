/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PlanarKatoTranslation
public import LeanPool.C187.C187PlanarRelativeHeatTail
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic

/-! Spatial translation continuity of the original planar Kato occupation. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

/-- On a compact positive time interval, the difference at the translated
potential is controlled by a local L¹ difference and a wide Gaussian tail. -/
theorem pairHeatAverage_translate_sub_late_le {w : KatoPlane → ℝ}
    (hw : Measurable w) {δ s T R : ℝ} (hδ : 0 < δ) (hs : δ ≤ s)
    (hsT : s ≤ T) (hR : 0 ≤ R) {B : ℝ≥0∞}
    (hB : ∀ t, δ ≤ t → ∀ a, pairHeatAverage w t a ≤ B) (z h : KatoPlane) :
    pairHeatAverage (fun y => w (y + h) - w y) s z ≤
      ENNReal.ofReal ((4 * Real.pi * δ)⁻¹) *
          (∫⁻ y in closedBall z R, ENNReal.ofReal |w (y + h) - w y|) +
        ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (8 * T))) * (B + B) := by
  let v (y : KatoPlane) := w (y + h) - w y
  let f (y : KatoPlane) := relativeHeat s (z - y) * ENNReal.ofReal |v y|
  have hs₀ : 0 < s := hδ.trans_le hs
  have hwide : pairHeatAverage v (2 * s) z ≤ B + B := by
    have hs₂ : δ ≤ 2 * s := by linarith
    exact (pairHeatAverage_translate_sub_le hw (2 * s) z h).trans
      (add_le_add (hB _ hs₂ _) (hB _ hs₂ _))
  change (∫⁻ y, f y) ≤ _
  rw [← lintegral_add_compl f (measurableSet_closedBall (x := z) (ε := R))]
  exact add_le_add
    (lintegral_closedBall_heat_translate_sub_le (w := w) hδ hs z h R)
    ((setLIntegral_relativeHeat_tail_le (v := v) hs₀ hsT hR z).trans
      (mul_le_mul_right hwide _))

private theorem tendsto_gaussian_tail_factor {T : ℝ} (hT : 0 < T) :
    Tendsto (fun R : ℝ => ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (8 * T))))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
    tendsto_pow_atTop two_ne_zero
  have hrate : Tendsto (fun R : ℝ => R ^ 2 / (8 * T)) atTop atTop :=
    hpow.atTop_div_const (by positivity)
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(R ^ 2) / (8 * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp
        (tendsto_neg_atBot_iff.2 hrate)
  have hscaled : Tendsto (fun R : ℝ => 2 * Real.exp (-(R ^ 2) / (8 * T))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (2 : ℝ)
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hscaled

/-- Small shifts of the exact potential in the planar heat occupation vanish
at every fixed starting center and every positive finite time horizon. -/
theorem tendsto_lintegral_pairHeatAverage_translate_sub {w : KatoPlane → ℝ}
    (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {T : ℝ} (hT : 0 < T) (z : KatoPlane) :
    Tendsto (fun h : KatoPlane =>
      ∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage (fun y => w (y + h) - w y) s z)
      (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  let e := ε / 3
  have he : 0 < e := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  have heSum : e + e + e = ε := by
    calc
      _ = e * 3 := by ring
      _ = ε := ENNReal.div_mul_cancel three_ne_zero ENNReal.ofNat_ne_top
  have hsmall : Tendsto (fun t => 2 * planarKato w t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hKato (a := 2) (Or.inr ENNReal.ofNat_ne_top)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hbefore : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < T :=
    (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδsmall, hδ, hδT⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hsmall e he).and (hpos.and hbefore)).exists
  obtain ⟨B, hBfinite, hB⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hδ
  let m : ℝ≥0∞ := volume (Ioc δ T)
  have hm : m ≠ ∞ := by
    change volume (Ioc δ T) ≠ ∞
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let tail (R : ℝ) := ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (8 * T))) * (B + B)
  have htail : Tendsto tail atTop (𝓝 0) := by
    simpa only [tail, zero_mul] using
      ENNReal.Tendsto.mul_const (tendsto_gaussian_tail_factor hT)
        (Or.inr (ENNReal.add_ne_top.2 ⟨hBfinite.ne, hBfinite.ne⟩))
  have hweightedTail : Tendsto (fun R => m * tail R) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail (Or.inr hm)
  obtain ⟨R, htailR, hR⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hweightedTail e he).and (eventually_ge_atTop 0)).exists
  let c := ENNReal.ofReal ((4 * Real.pi * δ)⁻¹)
  let localMass (h : KatoPlane) :=
    ∫⁻ y in closedBall z R, ENNReal.ofReal |w (y + h) - w y|
  have hlocal : Tendsto (fun h => c * localMass h) (𝓝 0) (𝓝 0) := by
    simpa only [localMass, mul_zero] using
      ENNReal.Tendsto.const_mul (tendsto_lintegral_closedBall_translate_sub hw hKato z R)
        (a := c) (Or.inr ENNReal.ofReal_ne_top)
  have hweightedLocal : Tendsto (fun h => m * (c * localMass h)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlocal (Or.inr hm)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hweightedLocal e he] with h hh
  let v (y : KatoPlane) := w (y + h) - w y
  have hlate : (∫⁻ s in Ioc δ T, pairHeatAverage v s z) ≤ e + e := by
    calc
      _ ≤ ∫⁻ _ in Ioc δ T, c * localMass h + tail R := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        exact pairHeatAverage_translate_sub_late_le hw hδ hs.1.le hs.2 hR hB z h
      _ = m * (c * localMass h) + m * tail R := by
        rw [setLIntegral_const, mul_comm _ m, mul_add]
      _ ≤ e + e := add_le_add hh htailR
  change (∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage v s z) ≤ ε
  calc
    _ = (∫⁻ s in Ioc (0 : ℝ) δ, pairHeatAverage v s z) +
          ∫⁻ s in Ioc δ T, pairHeatAverage v s z := by
      rw [← Ioc_union_Ioc_eq_Ioc hδ.le hδT.le,
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    _ ≤ e + (e + e) := add_le_add
      ((lintegral_pairHeatAverage_translate_sub_le_kato hw δ z h).trans hδsmall) hlate
    _ = ε := (add_assoc e e e).symm.trans heSum

end C187.PassB
