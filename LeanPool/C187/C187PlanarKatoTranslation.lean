/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.C187.C187KatoLocalMass
public import Mathlib.Analysis.Normed.Group.Lemmas
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Tactic

/-! Translation estimates for the original measurable planar Kato potential. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

/-- A translation of the potential translates the center of the same heat row. -/
theorem pairHeatAverage_translate (w : KatoPlane → ℝ) (s : ℝ) (a h : KatoPlane) :
    pairHeatAverage (fun y => w (y + h)) s a = pairHeatAverage w s (a + h) := by
  let f (y : KatoPlane) := relativeHeat s (a + h - y) * ENNReal.ofReal |w y|
  calc
    _ = ∫⁻ y, f (y + h) := by
      unfold pairHeatAverage
      apply lintegral_congr
      intro y
      have hy : a + h - (y + h) = a - y := by abel
      simp only [f, hy]
    _ = ∫⁻ y, f y := lintegral_add_right_eq_self f h
    _ = _ := rfl

/-- The absolute translated difference is bounded by the two original heat rows. -/
theorem pairHeatAverage_translate_sub_le {w : KatoPlane → ℝ}
    (hw : Measurable w) (s : ℝ) (a h : KatoPlane) :
    pairHeatAverage (fun y => w (y + h) - w y) s a ≤
      pairHeatAverage w s (a + h) + pairHeatAverage w s a := by
  let f (y : KatoPlane) := relativeHeat s (a - y) * ENNReal.ofReal |w (y + h)|
  let g (y : KatoPlane) := relativeHeat s (a - y) * ENNReal.ofReal |w y|
  have hf : Measurable f := by
    have hHeat : Measurable (fun y : KatoPlane => relativeHeat s (a - y)) := by
      unfold relativeHeat
      fun_prop
    have hShift : Measurable (fun y : KatoPlane => y + h) := measurable_id.add_const h
    have hW : Measurable (fun y : KatoPlane => ENNReal.ofReal |w (y + h)|) :=
      (continuous_abs.measurable.comp (hw.comp hShift)).ennreal_ofReal
    exact hHeat.mul hW
  calc
    _ ≤ ∫⁻ y, f y + g y := by
      unfold pairHeatAverage
      apply lintegral_mono
      intro y
      dsimp only [f, g]
      rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs] using norm_sub_le (w (y + h)) (w y)
    _ = (∫⁻ y, f y) + ∫⁻ y, g y := lintegral_add_left hf g
    _ = _ := by
      change pairHeatAverage (fun y => w (y + h)) s a + pairHeatAverage w s a = _
      rw [pairHeatAverage_translate]

/-- Uniform initial-time bound for translating the actual potential by any
planar shift. The supremum in `planarKato` stays outside the time integral. -/
theorem lintegral_pairHeatAverage_translate_sub_le_kato {w : KatoPlane → ℝ}
    (hw : Measurable w) (T : ℝ) (a h : KatoPlane) :
    (∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage (fun y => w (y + h) - w y) s a) ≤
      2 * planarKato w T := by
  calc
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage w s (a + h) + pairHeatAverage w s a :=
      lintegral_mono fun s => pairHeatAverage_translate_sub_le hw s a h
    _ = (∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage w s (a + h)) +
        ∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage w s a :=
      lintegral_add_left (measurable_pairHeatAverage hw (a + h)) _
    _ ≤ planarKato w T + planarKato w T := by
      exact add_le_add (le_iSup (fun c => ∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage w s c) (a + h))
        (le_iSup (fun c => ∫⁻ s in Ioc (0 : ℝ) T, pairHeatAverage w s c) a)
    _ = _ := (two_mul _).symm

/-- Small spatial translations of the exact Kato potential converge in L¹
on every fixed bounded planar region. -/
theorem tendsto_lintegral_closedBall_translate_sub {w : KatoPlane → ℝ}
    (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (a : KatoPlane) (R : ℝ) :
    Tendsto (fun h : KatoPlane =>
      ∫⁻ y in closedBall a R, ENNReal.ofReal |w (y + h) - w y|) (𝓝 0) (𝓝 0) := by
  let v := (closedBall a (R + 1)).indicator w
  let μ := (volume : Measure KatoPlane)
  have hloc := (locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato).1
  have hv : Integrable v μ :=
    (hloc.integrableOn_isCompact (isCompact_closedBall a (R + 1))).integrable_indicator
      measurableSet_closedBall
  have hv₁ : MemLp v 1 μ := memLp_one_iff_integrable.mpr hv
  let V : Lp ℝ 1 μ := hv₁.toLp v
  let D (h : KatoPlane) : Lp ℝ 1 μ := (DomAddAct.mk h +ᵥ V) - V
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hd : Continuous D :=
    (continuous_vadd.comp (DomAddAct.continuous_mk.prodMk continuous_const)).sub continuous_const
  have hzero : D 0 = 0 := by simp [D]
  have hnorm : Tendsto (fun h => ‖D h‖ₑ) (𝓝 0) (𝓝 (0 : ℝ≥0∞)) := by
    have ht : Continuous (fun h : KatoPlane => ‖D h‖ₑ) := continuous_eNorm.comp hd
    simpa only [hzero, eNorm_zero] using ht.tendsto (0 : KatoPlane)
  have hV : (V : KatoPlane → ℝ) =ᵐ[μ] v := hv₁.coeFn_toLp
  have hfull (h : KatoPlane) :
      (∫⁻ y, ENNReal.ofReal |v (y + h) - v y| ∂μ) = ‖D h‖ₑ := by
    have hcomp := (measurePreserving_add_left μ h).quasiMeasurePreserving.ae_eq_comp hV
    have hshift := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk h) V
    have hrep : (D h : KatoPlane → ℝ) =ᵐ[μ] fun y => v (y + h) - v y := by
      filter_upwards [Lp.coeFn_sub (DomAddAct.mk h +ᵥ V) V, hshift, hcomp, hV]
        with y hy hs hc hvy
      change D h y = (DomAddAct.mk h +ᵥ V) y - V y at hy
      change (DomAddAct.mk h +ᵥ V) y = V (h + y) at hs
      change V (h + y) = v (h + y) at hc
      rw [hy, hs, hc, hvy, add_comm h y]
    calc
      _ = ∫⁻ y, ‖D h y‖ₑ ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hrep] with y hy
        rw [← ofReal_norm, hy, Real.norm_eq_abs]
      _ = _ := by rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_norm_sub_lt (0 : KatoPlane) (ε := 1) zero_lt_one] with h hh
  simp only [sub_zero] at hh
  rw [← hfull]
  calc
    _ = ∫⁻ y in closedBall a R, ENNReal.ofReal |v (y + h) - v y| := by
      apply setLIntegral_congr_fun measurableSet_closedBall
      intro y hy
      have hy' : y ∈ closedBall a (R + 1) :=
        closedBall_subset_closedBall (by linarith) hy
      have hyh : y + h ∈ closedBall a (R + 1) := by
        rw [mem_closedBall, dist_eq_norm] at hy ⊢
        rw [show y + h - a = (y - a) + h by abel]
        exact (norm_add_le _ _).trans (add_le_add hy hh.le)
      simp only [v, indicator_of_mem hy', indicator_of_mem hyh]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The planar Gaussian is bounded by its earlier-time peak, giving the
quantitative local L¹ control for the positive-time part of the occupation. -/
theorem lintegral_closedBall_heat_translate_sub_le {w : KatoPlane → ℝ}
    {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (a h : KatoPlane) (R : ℝ) :
    (∫⁻ y in closedBall a R, relativeHeat s (a - y) * ENNReal.ofReal |w (y+h) - w y|) ≤
      ENNReal.ofReal ((4 * Real.pi * δ)⁻¹) *
        ∫⁻ y in closedBall a R, ENNReal.ofReal |w (y+h) - w y| := by
  let c := ENNReal.ofReal ((4 * Real.pi * δ)⁻¹)
  have hs₀ := hδ.trans_le hs
  have hpeak (y : KatoPlane) : relativeHeat s (a - y) ≤ c := by
    unfold relativeHeat
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (4 * Real.pi * s)⁻¹ := by
        apply mul_le_of_le_one_right (by positivity)
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
      _ ≤ _ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))
  calc
    _ ≤ ∫⁻ y in closedBall a R, c * ENNReal.ofReal |w (y+h) - w y| :=
      lintegral_mono fun y => mul_le_mul_left (hpeak y) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end C187.PassB
