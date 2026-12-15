/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.C187.C187KatoLocalMass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Measure

/-! Local L¹ continuity of translations, used for the actual Kato
mollification without assuming global L¹ integrability. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

theorem tendsto_lintegral_local_translation
    {w : KatoPlane → ℝ} (hw : Measurable w) (hLocal : LocallyIntegrable w volume)
    (R : ℝ) :
    Tendsto (fun a : KatoPlane => ∫⁻ x in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |w (x-a) - w x|) (𝓝 0) (𝓝 0) := by
  let K := closedBall (0 : KatoPlane) R
  let Kbig := closedBall (0 : KatoPlane) (R+1)
  let u := Kbig.indicator w
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hKb : MeasurableSet Kbig := measurableSet_closedBall
  have hu : Integrable u :=
    (integrable_indicator_iff hKb).mpr (hLocal.integrableOn_isCompact (isCompact_closedBall _ _))
  have hum : Measurable u := hw.indicator hKb
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let b := (ε/2)/2
  have hb : 0 < b := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨g, hgc, hError, hg, _⟩ := hu.exists_hasCompactSupport_lintegral_sub_le hb.ne'
  let e (x : KatoPlane) := ENNReal.ofReal |u x - g x|
  have hem : Measurable e := by unfold e; fun_prop
  have he : (∫⁻ x, e x) ≤ b := by
    simpa only [e, Real.eNorm_eq_ofReal_abs] using hError
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  let d (a x : KatoPlane) := ENNReal.ofReal |g (x-a) - g x|
  have hSmall : Tendsto (fun a => ∫⁻ x in K, d a x) (𝓝 0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume.restrict K) (l := 𝓝 (0 : KatoPlane)) (F := d) (f := fun _ => 0) (fun _ =>
          ENNReal.ofReal (M+M))
      (Eventually.of_forall (fun a => by unfold d; fun_prop)) ?_ ?_ ?_
    · simpa only [lintegral_zero] using h
    · refine Eventually.of_forall fun a => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_
      exact (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hM (x-a))
        (by simpa [Real.norm_eq_abs] using hM x))
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_closedBall_lt_top)).ne
    · refine ae_of_all _ fun x => ?_
      have hg' : Continuous (fun a : KatoPlane => g (x-a) - g x) :=
        (hg.comp (continuous_const.sub continuous_id)).sub continuous_const
      have hgd := (ENNReal.continuous_ofReal.comp (continuous_abs.comp hg')).tendsto 0
      simpa only [Function.comp_def, d, sub_zero, sub_self, abs_zero, ENNReal.ofReal_zero] using hgd
  have hNear : ∀ᶠ a : KatoPlane in 𝓝 0, ‖a‖ ≤ 1 := by
    filter_upwards [closedBall_mem_nhds (0 : KatoPlane) zero_lt_one] with a ha
    simpa only [mem_closedBall, dist_zero_right] using ha
  filter_upwards [hNear, ENNReal.tendsto_nhds_zero.mp hSmall b hb] with a ha hd
  have hTranslate : (∫⁻ x : KatoPlane, e (x-a)) = ∫⁻ x, e x := by
    have hEmb : MeasurableEmbedding (fun x : KatoPlane => x + -a) :=
      (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding
    simpa only [← sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure KatoPlane) (-a)).lintegral_comp_emb hEmb e
  have hDom (x : KatoPlane) (hx : x ∈ K) : ENNReal.ofReal |w (x-a) - w x| ≤
      e (x-a) + d a x + e x := by
    have hxR : ‖x‖ ≤ R := by simpa only [K, mem_closedBall, dist_zero_right] using hx
    have hxBig : x ∈ Kbig := by
      simp only [Kbig, mem_closedBall, dist_zero_right]
      linarith
    have hxa : x-a ∈ Kbig := by
      simp only [Kbig, mem_closedBall, dist_zero_right]
      exact (norm_sub_le _ _).trans (add_le_add hxR ha)
    have hux := indicator_of_mem hxBig w
    have hua := indicator_of_mem hxa w
    dsimp only [e, d, u]
    rw [hux, hua, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = |(w (x-a) - g (x-a)) + (g (x-a) - g x) + (g x - w x)| := by
        congr 1
        ring
      _ ≤ |(w (x-a) - g (x-a)) + (g (x-a) - g x)| + |g x - w x| := abs_add_le _ _
      _ ≤ |w (x-a) - g (x-a)| + |g (x-a) - g x| + |g x - w x| :=
        add_le_add_left (abs_add_le _ _) _
      _ = _ := by rw [abs_sub_comm (g x) (w x)]
  calc
    _ ≤ ∫⁻ x in K, e (x-a) + d a x + e x := setLIntegral_mono' hKm hDom
    _ = (∫⁻ x in K, e (x-a)) + (∫⁻ x in K, d a x) + ∫⁻ x in K, e x := by
      have hea : Measurable (fun x => e (x-a)) := hem.comp (measurable_id.sub_const a)
      rw [lintegral_add_right _ hem, lintegral_add_left hea]
    _ ≤ b + b + b := by
      have hEa := (setLIntegral_le_lintegral K (fun x => e (x-a))).trans (hTranslate.le.trans he)
      have hEx := (setLIntegral_le_lintegral K e).trans he
      exact add_le_add (add_le_add hEa hd) hEx
    _ ≤ ε := by
      have hbb : b+b = ε/2 := ENNReal.add_halves _
      have hεb : b ≤ ε/2 := by rw [← hbb]; exact le_self_add
      calc
        b+b+b ≤ ε/2 + ε/2 := add_le_add hbb.le hεb
        _ = ε := ENNReal.add_halves ε

end C187.PassB
