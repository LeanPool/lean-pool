/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.NativeTorusDurationKernels
public import LeanPool.TwoHarmonicPrice.NativeTorusReversalEntropy

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical Appendix B lower frontier from the native window KL budget -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace C201.AppendixB

variable {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)

private theorem torusPath_squaredDisplacement_reverse_integrable
    (P : Measure (TorusLiftedPath period))
    (hP : Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2) P) :
    Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
      (P.map (reverseTorusLiftedPath period)) := by
  apply
    (integrable_map_measure
        ((measurable_torusVisibleDisplacement period vis).pow_const 2).aestronglyMeasurable
        (measurable_reverseTorusLiftedPath period).aemeasurable).2
  change
    Integrable
      (fun p => (torusVisibleDisplacement period vis (reverseTorusLiftedPath period p)) ^ 2) P
  simpa only [torusVisibleDisplacement_reverse, neg_sq] using hP

/-- On the actual signed path laws the cosine expectation is the forward
measurement, since literal path reversal negates the signed lift. -/
theorem torusDurationClockCorrelation_eq_forward (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] (n : ℕ) :
    torusDurationClockCorrelation period vis P n =
      physicalFrontierCorrelation
        ((expMeasure 1).compProd (torusDurationForwardKernel period P)) n
        (fun tp => torusVisibleDisplacement period vis tp.2) := by
  let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let K := torusDurationForwardKernel period P
  let L := torusDurationReverseKernel period P
  let A := midpointKernelAverage K L
  let g : TorusLiftedPath period → ℝ := fun p =>
    Real.cos ((n : ℝ) * torusVisibleDisplacement period vis p)
  have hgm : Measurable g :=
    Real.continuous_cos.measurable.comp
      (measurable_const.mul (measurable_torusVisibleDisplacement period vis))
  have hbound (p : TorusLiftedPath period) : ‖g p‖ ≤ 1 := by
    simpa only [g, Real.norm_eq_abs] using
      Real.abs_cos_le_one ((n : ℝ) * torusVisibleDisplacement period vis p)
  have gint (μ : Measure (TorusLiftedPath period)) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have jint (μ : Measure (ℝ × TorusLiftedPath period)) [IsFiniteMeasure μ] :
    Integrable (g ∘ Prod.snd) μ :=
    Integrable.of_bound (hgm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ (fun x => hbound x.2))
  change
    (∫ p, (g ∘ Prod.snd) p ∂(expMeasure 1).compProd A) =
      ∫ p, (g ∘ Prod.snd) p ∂(expMeasure 1).compProd K
  rw [Measure.integral_compProd (jint _), Measure.integral_compProd (jint _)]
  apply integral_congr_ae
  exact
    ae_of_all _ fun t => by
      change (∫ p, g p ∂A t) = ∫ p, g p ∂K t
      have hL : L t = (K t).map (reverseTorusLiftedPath period) := by
        simp only [L, K, torusDurationReverseKernel_apply, torusDurationForwardKernel_apply]
      have hrev : (∫ p, g p ∂L t) = ∫ p, g p ∂K t := by
        rw [hL,
          integral_map (measurable_reverseTorusLiftedPath period).aemeasurable
            hgm.aestronglyMeasurable]
        apply integral_congr_ae
        exact
          ae_of_all _ fun p => by
            simp only [g, torusVisibleDisplacement_reverse, mul_neg, Real.cos_neg]
      rw [show A t = ENNReal.ofReal (1 / 2 : ℝ) • (K t + L t) from
          midpointKernelAverage_apply K L t,
        integral_smul_measure, integral_add_measure (gint (K t)) (gint (L t)), hrev,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
      ring

open _root_.C201.AppendixB.Path

/-- The duration-clock lower bound needs only the actual duration moment
bound and the actual time-reversal KL. -/
theorem torusStationaryPath_epigraph_of_windowKL_and_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → TorusLiftedTrajectory period)
    (hStat : TorusLiftedStationary period (μ.map ξ))
    (hMarkov :
      ∀ h : ℝ≥0,
        0 < h → TorusPathMarkovAtMidpoint period (torusDurationLaw period (μ.map ξ) h))
    (m B : ℝ) (hm : 0 < m)
    (hMoment :
      ∀ h : ℝ≥0,
        0 < h →
          Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
              (torusDurationLaw period (μ.map ξ) h) ∧
            (∫ p,
                (torusVisibleDisplacement period vis p) ^
                  2 ∂(torusDurationLaw period (μ.map ξ) h)) ≤
              2 * m * (h : ℝ) + 2 * B * Real.sqrt (2 * m) * (h : ℝ) * Real.sqrt (h : ℝ) +
                B ^ 2 * (h : ℝ) ^ 2)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hKL :
      ∀ h : ℝ≥0,
        0 < h →
          klDiv (torusDurationLaw period (μ.map ξ) h)
              ((torusDurationLaw period (μ.map ξ) h).map (reverseTorusLiftedPath period)) ≤
            ENNReal.ofReal (σ * (h : ℝ))) :
    ((1 - torusDurationClockCorrelation period vis (μ.map ξ) 1) / m,
        (1 - torusDurationClockCorrelation period vis (μ.map ξ) 2) / m, σ / m) ∈
      frontierEpigraph := by
  let P := μ.map ξ
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let K := torusDurationForwardKernel period P
  let L := torusDurationReverseKernel period P
  let Z := torusVisibleDisplacement period vis
  have hlaw (t : ℝ) : K t = torusDurationLaw period P t.toNNReal :=
    torusDurationForwardKernel_apply period P t
  have hrev (t : ℝ) : L t = (K t).map (reverseTorusLiftedPath period) := by
    rw [hlaw, show L t = _ from torusDurationReverseKernel_apply period P t]
  have hACwindow (h : ℝ≥0) (hh : 0 < h) :
    torusDurationLaw period P h ≪
      (torusDurationLaw period P h).map (reverseTorusLiftedPath period) :=
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKL h hh))).1
  have hAC (t : ℝ) : K t ≪ L t := by
    by_cases ht : 0 < t
    · rw [hrev, hlaw]
      exact hACwindow _ (Real.toNNReal_pos.mpr ht)
    · exact
        (show L t = K t from
              torusDurationReverseKernel_nonpos period P (le_of_not_gt ht)).symm ▸
          Measure.AbsolutelyContinuous.refl (K t)
  have hbudget (t : ℝ) (ht : 0 ≤ t) : klDiv (K t) (L t) ≤ ENNReal.ofReal (σ * t) := by
    rcases ht.eq_or_lt with rfl | hp
    · rw [show L 0 = K 0 from torusDurationReverseKernel_nonpos period P le_rfl, klDiv_self]
      exact zero_le
    · rw [hrev, hlaw]
      simpa only [Real.coe_toNNReal t hp.le] using hKL t.toNNReal (Real.toNNReal_pos.mpr hp)
  let A := midpointKernelAverage K L
  let u (t : ℝ) (p : TorusLiftedPath period) := |midpointKernelLog K L (t, p)|
  let w (t : ℝ) (p : TorusLiftedPath period) := midpointWeight (midpointRNLog (K t) (L t) p)
  have hlog (t : ℝ) :
    (fun p => midpointKernelLog K L (t, p)) =ᵐ[A t] midpointRNLog (K t) (L t) :=
    midpointKernelLog_average_slice K L t (hAC t)
  have hweighted (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p => (Z p) ^ 2 * midpointWeight (u t p)) (A t) ∧
      (∫ p, (Z p) ^ 2 * midpointWeight (u t p) ∂A t) ≤ (2 * m) * t := by
    rcases ht.eq_or_lt with rfl | hp
    · have hzero : ∀ᵐ p ∂K 0, Z p = 0 := by
        rw [hlaw, Real.toNNReal_zero]
        exact torusDurationLaw_zero_displacement period P vis
      have hzero' : ∀ᵐ p ∂A 0, Z p = 0 := by
        rw [show A 0 = _ from midpointKernelAverage_apply K L 0,
          show L 0 = K 0 from torusDurationReverseKernel_nonpos period P le_rfl]
        exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hzero, hzero⟩) _
      have hz : (fun p => (Z p) ^ 2 * midpointWeight (u 0 p)) =ᵐ[A 0] (fun _ => 0) := by
        filter_upwards [hzero'] with p hzp
        simp only [hzp, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
      exact
        ⟨(integrable_congr hz).2 (integrable_const 0), by
          rw [integral_congr_ae hz, integral_zero, mul_zero]⟩
    · have hp' : 0 < t.toNNReal := Real.toNNReal_pos.mpr hp
      have hraw : Integrable (fun p => (Z p) ^ 2) (K t) := by
        rw [hlaw]
        exact (hMoment _ hp').1
      have hrawL : Integrable (fun p => (Z p) ^ 2) (L t) := by
        rw [hrev]
        exact torusPath_squaredDisplacement_reverse_integrable period vis (K t) hraw
      have hmixed : Integrable (fun p => (Z p) ^ 2) (A t) := by
        rw [show A t = _ from midpointKernelAverage_apply K L t]
        exact (hraw.add_measure hrawL).smul_measure ENNReal.ofReal_ne_top
      have hwm : Measurable (w t) :=
        continuous_midpointWeight.measurable.comp (measurable_midpointRNLog (K t) (L t))
      have hZmi : Integrable (fun p => w t p * (Z p) ^ 2) (A t) :=
        hmixed.mono_nonneg
          (hwm.mul
              ((measurable_torusVisibleDisplacement period vis).pow_const
                2)).aestronglyMeasurable
          (ae_of_all _ fun p => mul_nonneg (midpointWeight_nonneg _) (sq_nonneg _))
          (ae_of_all _ fun p => mul_le_of_le_one_left (sq_nonneg _) (midpointWeight_le_one _))
      have hread :
        (fun p => (Z p) ^ 2 * midpointWeight (u t p)) =ᵐ[A t] (fun p => w t p * (Z p) ^ 2) := by
        filter_upwards [hlog t] with p hp
        change
          (Z p) ^ 2 * midpointWeight |midpointKernelLog K L (t, p)| =
            midpointWeight (midpointRNLog (K t) (L t) p) * (Z p) ^ 2
        rw [hp, midpointWeight_abs, mul_comm]
      refine ⟨(integrable_congr hread).2 hZmi, ?_⟩
      rw [integral_congr_ae hread, show A t = _ from midpointKernelAverage_apply K L t]
      simp only [w, hrev, hlaw]
      change torusPathWeightedMoment period vis (torusDurationLaw period P t.toNNReal) ≤ _
      have hw :=
        torusStationaryPath_weightedDisplacement_of_moment period vis P hStat hMarkov
          hACwindow m B hMoment _ hp'
      simpa only [Real.coe_toNNReal t hp.le] using hw
  have hentropy (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p => 2 * (u t p * Real.tanh (u t p))) (A t) ∧
      (∫ p, 2 * (u t p * Real.tanh (u t p)) ∂A t) ≤ σ * t := by
    have hKLt := hbudget t ht
    rw [hrev] at hKLt
    have h := torusPath_midpointRN_entropy_budget period (K t) (mul_nonneg hσ ht) hKLt
    have hsame :
      (fun p => 2 * (u t p * Real.tanh (u t p))) =ᵐ[A t]
        (fun p =>
          2 * |midpointRNLog (K t) (L t) p| * Real.tanh |midpointRNLog (K t) (L t) p|) := by
      filter_upwards [hlog t] with p hp
      change
        2 * (|midpointKernelLog K L (t, p)| * Real.tanh |midpointKernelLog K L (t, p)|) = _
      rw [hp, mul_assoc]
    have ha :
      A t = ENNReal.ofReal (1 / 2 : ℝ) • (K t + (K t).map (reverseTorusLiftedPath period)) := by
      rw [← hrev]
      exact midpointKernelAverage_apply K L t
    refine ⟨(integrable_congr hsame).2 ?_, ?_⟩
    · rw [ha, hrev]
      exact h.1
    · rw [integral_congr_ae hsame, ha, hrev]
      exact h.2
  exact
    physicalFrontierEpigraph_mem_of_expClock K L (ae_of_all _ hAC) hm
      ((measurable_torusVisibleDisplacement period vis).comp measurable_snd)
      (fun t ht => (hweighted t ht).1) (fun t ht => (hweighted t ht).2)
      (fun t ht => (hentropy t ht).1) (fun t ht => (hentropy t ht).2)

end C201.AppendixB
