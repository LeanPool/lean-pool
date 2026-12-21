/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.ContinuumTails

/-! Uniform absolute moments of the tagged evaluation products. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedHitTail_signed_integrable {μ : Measure HitPoint} {f : HitPoint → ℝ}
    (hf : Measurable f) (hi : Integrable (fun p => hitTailWeight p * |f p|) μ) :
    Integrable f μ := by
  apply (integrable_norm_iff hf.aestronglyMeasurable).mp
  simpa only [Real.norm_eq_abs] using
    packedHitTail_unweight (show Measurable (fun p => |f p|) from
      continuous_abs.measurable.comp hf) (fun _ => abs_nonneg _) hi

theorem packedHitEval_exponential_moment {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    let w := fun p : HitPoint => Real.exp (|p.1| + |p.2.1| + |p.2.2|)
    let P := packedConjugatingWeight ξ
    let K := fun (u v : Fin m × ℝ) (p : HitPoint) =>
      continuumHittingFactor h r ξ p u * continuumFreeFactor h r ξ p.1 v
    let Kε := fun (ε : TASEP.Positive) (u v : Fin m × ℝ) (p : HitPoint) =>
      packedHittingFactor h ε r ξ b p u * packedFreeFactor h ε r ξ b p.1 v
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
        Integrable (K u v) (continuumHitMeasure h) ∧
        Integrable (fun p => w p * |K u v p|) (continuumHitMeasure h) ∧
        (∫ p, w p * |K u v p| ∂continuumHitMeasure h) ≤ C * P u / P v) ∧
      ∀ᶠ ε in positiveAtZero,
        ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
          Integrable (Kε ε u v) (packedHitMeasure h ε) ∧
          Integrable (fun p => w p * |Kε ε u v p|) (packedHitMeasure h ε) ∧
          (∫ p, w p * |Kε ε u v p| ∂packedHitMeasure h ε) ≤ C * P u / P v := by
  obtain ⟨C₀, hC₀, _, hc⟩ := packedHitTail_continuum_moments h r ξ b
  obtain ⟨C₁, _, hp⟩ := packedHitTail_packed_moments h r ξ b
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left ..), ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨hi, hb⟩ := hc u hu v hv
    have hm := packedHitTail_eval_measurable (continuumHittingFactor h r ξ) (continuumFreeFactor h r
      ξ)
      (packedHitTail_continuum_hit_joint h r ξ) (packedHitTail_continuum_free_joint h r ξ) u v
    exact ⟨packedHitTail_signed_integrable hm hi, hi,
      hb.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (packedConjugatingWeight_pos ξ u).le)
        (packedConjugatingWeight_pos ξ v).le)⟩
  · filter_upwards [hp] with ε hp
    intro u hu v hv
    obtain ⟨hi, hb⟩ := hp.2 u hu v hv
    have hm := packedHitTail_eval_measurable (packedHittingFactor h ε r ξ b) (packedFreeFactor h ε r
      ξ b)
      (packedHitTail_hit_joint h ε r ξ b) (packedHitTail_free_joint h ε r ξ b) u v
    exact ⟨packedHitTail_signed_integrable hm hi, hi,
      hb.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (packedConjugatingWeight_pos ξ u).le)
        (packedConjugatingWeight_pos ξ v).le)⟩

end KPZDirectedLandscape.KPZFixedPoint
