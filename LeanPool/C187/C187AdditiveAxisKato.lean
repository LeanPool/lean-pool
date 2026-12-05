/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AxisHeatLocalMass

/-! # Additive axis Kato -/

@[expose] public section

open Filter MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal Topology

namespace C187.PassB

noncomputable section

private theorem pairHeatAverage_eq_gaussian {w : KatoPlane → ℝ} (hw : Measurable w)
    {t : ℝ} (ht : 0 < t) (a : KatoPlane) :
    pairHeatAverage w t a =
      ∫⁻ y, ENNReal.ofReal |w y| ∂planeGaussian a (t.toNNReal+t.toNNReal) := by
  rw [planeGaussian_relativeHeat a ht, lintegral_withDensity_eq_lintegral_mul _
    (by unfold relativeHeat; fun_prop) (by fun_prop)]
  rfl

private theorem pairHeatAverage_fst_eq_axis {f : ℝ → ℝ} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    pairHeatAverage (fun z => f z.1) t (a,b) = axisAbsoluteHeatAverage f t a := by
  rw [pairHeatAverage_eq_gaussian (w := fun z => f z.1) (hf.comp measurable_fst) ht]
  unfold planeGaussian axisAbsoluteHeatAverage
  rw [lintegral_prod _ (by fun_prop)]
  simp

private theorem pairHeatAverage_snd_eq_axis {f : ℝ → ℝ} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    pairHeatAverage (fun z => f z.2) t (a,b) = axisAbsoluteHeatAverage f t b := by
  rw [pairHeatAverage_eq_gaussian (w := fun z => f z.2) (hf.comp measurable_snd) ht]
  unfold planeGaussian axisAbsoluteHeatAverage
  rw [lintegral_prod _ (by fun_prop)]
  simp

private theorem axisHeat_le_additive {w : KatoPlane → ℝ} (hw : Measurable w)
    {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (heq : ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    axisAbsoluteHeatAverage f t a ≤ pairHeatAverage w t (a,b) + axisAbsoluteHeatAverage h t b := by
  rw [← pairHeatAverage_fst_eq_axis hf ht a b, ← pairHeatAverage_snd_eq_axis hh ht a b,
    pairHeatAverage_eq_gaussian (w := fun z => f z.1) (hf.comp measurable_fst) ht,
    pairHeatAverage_eq_gaussian (w := fun z => h z.2) (hh.comp measurable_snd) ht,
        pairHeatAverage_eq_gaussian hw ht]
  let μ := planeGaussian (a,b) (t.toNNReal+t.toNNReal)
  change (∫⁻ y, ENNReal.ofReal |f y.1| ∂μ) ≤
    (∫⁻ y, ENNReal.ofReal |w y| ∂μ) + (∫⁻ y, ENNReal.ofReal |h y.2| ∂μ)
  have hAC : μ ≪ (volume : Measure KatoPlane) := by
    unfold μ
    rw [planeGaussian_relativeHeat _ ht]
    exact withDensity_absolutelyContinuous _ _
  rw [← lintegral_add_left (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [hAC.ae_le heq] with z hz
  have hle : |f z.1| ≤ |w z| + |h z.2| := by
    have := abs_sub (w z) (h z.2)
    rwa [show w z - h z.2 = f z.1 by linarith] at this
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

private theorem pairHeatAverage_additive_axis_le {w : KatoPlane → ℝ} (hw : Measurable w)
    {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (heq : ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    (hLocal : LocallyIntegrable h volume) {B : ℝ}
    (hB : ∀ a : ℝ, (∫ y in closedBall a 1, |h y|) ≤ B) {T : ℝ} (_hT : 0 < T)
    (a : KatoPlane) :
    2 * (∫⁻ t in Ioc (0 : ℝ) T, pairHeatAverage (fun z => f z.1) t a) ≤
      2 * planarKato w T + ENNReal.ofReal B * ENNReal.ofReal T := by
  let μ := (volume : Measure ℝ).restrict (closedBall (0 : ℝ) 1)
  let τ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) T)
  let W (p : ℝ × ℝ) := pairHeatAverage w p.1 (a.1,p.2)
  let H (p : ℝ × ℝ) := pairHeatAverage (fun z => h z.2) p.1 (0,p.2)
  let F (t : ℝ) := pairHeatAverage (fun z => f z.1) t a
  have hmeas {v : KatoPlane → ℝ} (hv : Measurable v) (r : ℝ) :
      Measurable (fun p : ℝ × ℝ => pairHeatAverage v p.1 (r,p.2)) := by
    let K (p : (ℝ × ℝ) × KatoPlane) := relativeHeat p.1.1 ((r,p.1.2)-p.2) *
      ENNReal.ofReal |v p.2|
    have hK : Measurable K := by unfold K relativeHeat; fun_prop
    exact hK.lintegral_prod_right' (ν := (volume : Measure KatoPlane))
  have hW : Measurable W := hmeas hw a.1
  have hH : Measurable H := hmeas (hh.comp measurable_snd) 0
  have hμ : μ univ = 2 := by
    unfold μ
    rw [Measure.restrict_apply_univ, Real.volume_closedBall]
    norm_num
  have hτ : τ univ = ENNReal.ofReal T := by
    unfold τ
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hstep (t : ℝ) (ht : 0 < t) (b : ℝ) : F t ≤ W (t,b) + H (t,b) := by
    unfold F W H
    rw [show a = (a.1,a.2) from (Prod.eta a).symm, pairHeatAverage_fst_eq_axis hf ht,
      pairHeatAverage_snd_eq_axis hh ht]
    exact axisHeat_le_additive hw hf hh heq ht a.1 b
  calc
    _ = ∫⁻ t, ∫⁻ _b, F t ∂μ ∂τ := by
      change (2 : ℝ≥0∞) * (∫⁻ t, F t ∂τ) = _
      simp_rw [lintegral_const, hμ, mul_comm (F _) (2 : ℝ≥0∞)]
      exact (lintegral_const_mul' 2 F (by norm_num)).symm
    _ ≤ ∫⁻ t, ∫⁻ b, (W (t,b) + H (t,b)) ∂μ ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
      exact lintegral_mono (fun b => hstep t ht.1 b)
    _ = (∫⁻ t, ∫⁻ b, W (t,b) ∂μ ∂τ) + (∫⁻ t, ∫⁻ b, H (t,b) ∂μ ∂τ) := by
      rw [lintegral_lintegral, lintegral_add_left hW, lintegral_prod _ hW.aemeasurable,
        lintegral_prod _ hH.aemeasurable]
      exact (hW.add hH).aemeasurable
    _ ≤ _ := by
      apply add_le_add
      · rw [lintegral_lintegral_swap hW.aemeasurable]
        calc
          _ ≤ ∫⁻ b, planarKato w T ∂μ := lintegral_mono fun b =>
            le_iSup (fun x => ∫⁻ t in Ioc 0 T, pairHeatAverage w t x) (a.1,b)
          _ = _ := by rw [lintegral_const, hμ, mul_comm]
      · calc
          _ ≤ ∫⁻ t, ENNReal.ofReal B ∂τ := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
            simp only [H, pairHeatAverage_snd_eq_axis hh ht.1]
            exact lintegral_axisAbsoluteHeatAverage_unitBall_le hh hLocal hB t
          _ = _ := by rw [lintegral_const, hτ]


/-- The first lifted axis of an additive physical Kato interaction is itself
Kato. The averaging bound uses only the other axis's uniform unit-ball mass. -/
theorem planarKato_fst_of_ae_additive {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (heq : ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    (hLocal : LocallyIntegrable h volume) {B : ℝ}
    (hB : ∀ a : ℝ, (∫ y in closedBall a 1, |h y|) ≤ B) :
    Tendsto (planarKato fun z => f z.1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ᶠ T : ℝ in 𝓝[>] 0,
      planarKato (fun z => f z.1) T ≤ 2 * planarKato w T + ENNReal.ofReal B * ENNReal.ofReal T := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with T hT
    apply iSup_le
    intro a
    refine le_trans ?_ (pairHeatAverage_additive_axis_le hw hf hh heq hLocal hB hT a)
    exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hT : Tendsto (fun T : ℝ => ENNReal.ofReal T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hMajor := (ENNReal.Tendsto.const_mul hKato (a := (2 : ℝ≥0∞)) (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul hT (a := ENNReal.ofReal B) (Or.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero, add_zero] at hMajor
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
    (Eventually.of_forall fun _ => bot_le) hbound


private theorem pairHeatAverage_swap {w : KatoPlane → ℝ} (hw : Measurable w)
    {t : ℝ} (ht : 0 < t) (a : KatoPlane) :
    pairHeatAverage (fun z => w z.swap) t a = pairHeatAverage w t a.swap := by
  rw [pairHeatAverage_eq_gaussian (w := fun z => w z.swap) (hw.comp measurable_swap) ht,
    pairHeatAverage_eq_gaussian hw ht]
  unfold planeGaussian
  rw [lintegral_prod_symm _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  rfl

private theorem planarKato_swap {w : KatoPlane → ℝ} (hw : Measurable w) (T : ℝ) :
    planarKato (fun z => w z.swap) T = planarKato w T := by
  unfold planarKato
  have h (a : KatoPlane) :
      (∫⁻ t in Ioc (0 : ℝ) T, pairHeatAverage (fun z => w z.swap) t a) =
      ∫⁻ t in Ioc (0 : ℝ) T, pairHeatAverage w t a.swap :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => pairHeatAverage_swap hw ht.1 a
  simp_rw [h]
  let G (a : KatoPlane) := ∫⁻ t in Ioc (0 : ℝ) T, pairHeatAverage w t a
  change (⨆ a : KatoPlane, G a.swap) = ⨆ a : KatoPlane, G a
  apply le_antisymm
  · exact iSup_le fun a => le_iSup G a.swap
  · apply iSup_le
    intro a
    simpa only [Prod.swap_swap] using le_iSup (fun b => G b.swap) a.swap

/-- The second lifted axis is Kato by the same exact averaging argument. -/
theorem planarKato_snd_of_ae_additive {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (heq : ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    (hLocal : LocallyIntegrable f volume) {B : ℝ}
    (hB : ∀ a : ℝ, (∫ y in closedBall a 1, |f y|) ≤ B) :
    Tendsto (planarKato fun z => h z.2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hSw : ∀ᵐ z : KatoPlane ∂volume, w z.swap = h z.1 + f z.2 := by
    have hmp : MeasurePreserving (Prod.swap : KatoPlane → KatoPlane) :=
      Measure.measurePreserving_swap
    filter_upwards [hmp.quasiMeasurePreserving.ae heq] with z hz
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using hz
  have hK : Tendsto (planarKato fun z => w z.swap) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show planarKato (fun z => w z.swap) = planarKato w from funext (planarKato_swap hw)]
    exact hKato
  have hF := planarKato_fst_of_ae_additive (hw.comp measurable_swap) hK hh hf hSw hLocal hB
  change Tendsto (planarKato (fun z => (fun r : KatoPlane => h r.1) z.swap)) _ _
  rw [show planarKato (fun z => (fun r : KatoPlane => h r.1) z.swap) =
      planarKato (fun z => h z.1) from
    funext (planarKato_swap (w := fun z => h z.1) (hh.comp measurable_fst))]
  exact hF

end

end C187.PassB
