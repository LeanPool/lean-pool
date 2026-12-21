/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.ContinuumTails
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform cutoffs in the anchor, elapsed time, and hit height. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The open box of hitting points with all coordinates of absolute value less than `R`. -/
def hitCore (R : ℝ) : Set HitPoint :=
  {p | |p.1| < R ∧ |p.2.1| < R ∧ |p.2.2| < R}

private theorem packedHitTail_core_measurable (R : ℝ) : MeasurableSet (hitCore R) :=
  (measurableSet_lt continuous_fst.abs.measurable measurable_const).inter
    ((measurableSet_lt (continuous_fst.comp continuous_snd).abs.measurable measurable_const).inter
      (measurableSet_lt (continuous_snd.comp continuous_snd).abs.measurable measurable_const))

private theorem packedHitTail_compl_core {R : ℝ} {p : HitPoint} (hp : p ∈ (hitCore R)ᶜ) :
    R ≤ |p.1| + |p.2.1| + |p.2.2| := by
  change ¬ (|p.1| < R ∧ |p.2.1| < R ∧ |p.2.2| < R) at hp
  by_contra! h
  exact hp ⟨by linarith only [h, abs_nonneg p.2.1, abs_nonneg p.2.2],
    by linarith only [h, abs_nonneg p.1, abs_nonneg p.2.2],
    by linarith only [h, abs_nonneg p.1, abs_nonneg p.2.1]⟩

private theorem packedHitTail_cutoff {μ : Measure HitPoint} {F : HitPoint → ℝ}
    (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p) {C R : ℝ}
    (hi : Integrable (fun p => hitTailWeight p * F p) μ)
    (hb : (∫ p, hitTailWeight p * F p ∂μ) ≤ C) :
    Integrable F μ ∧ (∫ p in (hitCore R)ᶜ, F p ∂μ) ≤ Real.exp (-R) * C := by
  have hf := packedHitTail_unweight hF hF0 hi
  refine ⟨hf, ?_⟩
  have hnon (p : HitPoint) : 0 ≤ Real.exp (-R) * (hitTailWeight p * F p) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (zero_le_one.trans (hitTailWeight_one_le p)) (hF0 p))
  calc
    _ ≤ ∫ p in (hitCore R)ᶜ, Real.exp (-R) * (hitTailWeight p * F p) ∂μ := by
      apply setIntegral_mono_on hf.integrableOn (hi.const_mul _).integrableOn
        (packedHitTail_core_measurable R).compl
      intro p hp
      rw [← mul_assoc, mul_comm (Real.exp (-R) * hitTailWeight p)]
      apply le_mul_of_one_le_right (hF0 p)
      rw [hitTailWeight, ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [packedHitTail_compl_core hp])
    _ ≤ ∫ p, Real.exp (-R) * (hitTailWeight p * F p) ∂μ :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ hnon) (hi.const_mul _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)

theorem packedHitNorm_tail {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (η : ℝ) (hη : 0 < η) :
    Integrable (continuumHitNorm h r ξ b) (continuumHitMeasure h) ∧
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      (∫ p in (hitCore R)ᶜ, continuumHitNorm h r ξ b p ∂continuumHitMeasure h) ≤ η ∧
      ∀ᶠ ε in positiveAtZero,
        Integrable (packedHitNorm h ε r ξ b) (packedHitMeasure h ε) ∧
        (∫ p in (hitCore R)ᶜ, packedHitNorm h ε r ξ b p ∂packedHitMeasure h ε) ≤ η := by
  obtain ⟨C₀, hC₀, ⟨hc, hcb⟩, _⟩ := packedHitTail_continuum_moments h r ξ b
  obtain ⟨C₁, _, hp⟩ := packedHitTail_packed_moments h r ξ b
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left ..)
  have hc0 (p : HitPoint) : 0 ≤ continuumHitNorm h r ξ b p :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcm := packedHitTail_continuum_norm_measurable h r ξ b
  refine ⟨packedHitTail_unweight hcm hc0 hc, Real.log ((C + 1) / η), ?_⟩
  intro R hR
  have hx : 0 < (C + 1) / η := div_pos (by linarith) hη
  have he : (C + 1) / η ≤ Real.exp R :=
    (Real.exp_log hx).symm.trans_le (Real.exp_le_exp.mpr hR)
  have htail : Real.exp (-R) * C ≤ η := by
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos R)).mpr
      (le_trans (le_add_of_nonneg_right zero_le_one) (by linarith only [(div_le_iff₀ hη).mp he]))
  refine ⟨(packedHitTail_cutoff hcm hc0 hc (hcb.trans (le_max_left C₀ C₁))).2.trans htail, ?_⟩
  filter_upwards [hp] with ε hp
  obtain ⟨hi, hb⟩ := hp.1
  obtain ⟨hi', hb'⟩ := packedHitTail_cutoff (packedHitTail_packed_norm_measurable h ε r ξ b)
    (fun p => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (R := R)
    hi (hb.trans (le_max_right C₀ C₁))
  exact ⟨hi', hb'.trans htail⟩

end KPZDirectedLandscape.KPZFixedPoint
