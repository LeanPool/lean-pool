/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Slab.Neg
import LeanPool.FPPFluctuations.Many.Rise
import LeanPool.FPPFluctuations.Exp.Tail
import LeanPool.FPPFluctuations.Record.Basic

/-! # Condition (S) at large records and the envelope bound when it fails

The slab event gives a strict saving by using half of its passage-time deficit.
If (S) fails, a strict increase of the normalized envelope would force a large record.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Exp
open scoped ENNReal

namespace FPPFluctuations.Slab

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- At every large record, the slab event implies (S) (growth.tex l.441–445),
conditional on the conclusion of Lemma `negative`. -/
theorem condS_of_isRecord_of_neg (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L}) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → IsRecord X s → CondS X M := by
  obtain ⟨B₁, c₁, p₁, s₀, hB₁, hc₁, hp₁, hslab⟩ := slab_of_neg m M X hnorm hm hX hneg
  refine ⟨s₀, fun s hs hrecord => ?_⟩
  obtain ⟨E, _, hprob, hcost⟩ := hslab s hs hrecord
  have hs_pos : 0 < s := zero_lt_one.trans_le hrecord.1
  have henv_pos : 0 < envelope X s :=
    (Real.rpow_pos_of_pos hs_pos rhoExp).trans_le (trialScale_envelope X hrecord.1).2.1
  have hw_pos : 0 < wScale X s := Real.sqrt_pos.2 (mul_pos hs_pos henv_pos)
  let κ := c₁ * envelope X s / (2 * s)
  have hκ : 0 < κ := div_pos (mul_pos hc₁ henv_pos) (mul_pos zero_lt_two hs_pos)
  have hκs : κ * s = c₁ * envelope X s / 2 := by
    dsimp only [κ]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hs_pos.ne']
  have hsaving : s - c₁ * envelope X s < (1 - κ) * s := by
    rw [sub_mul, one_mul, hκs]
    linarith only [mul_pos hc₁ henv_pos]
  refine ⟨s, B₁ * wScale X s, κ, hs_pos, mul_pos hB₁ hw_pos, hκ, ?_⟩
  refine (ENNReal.ofReal_pos.mpr hp₁).trans_le (hprob.trans (measure_mono_ae ?_))
  filter_upwards [hcost] with ω hω hmem
  exact (hω hmem).trans_lt hsaving

/-- Failure of (S) bounds the envelope by a constant times `t ^ rhoExp`
(growth.tex l.445), conditional on the conclusion of Lemma `negative`. -/
theorem envelope_le_rpow_of_not_condS_of_neg (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L}) (hS : ¬ CondS X M) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → envelope X t ≤ C * t ^ rhoExp := by
  obtain ⟨s₀, hcond⟩ := condS_of_isRecord_of_neg m M X hnorm hm hX hneg
  let s := max 1 s₀
  have hs : 1 ≤ s := le_max_left _ _
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  refine ⟨max (envelope X s) (envelope X s / s ^ rhoExp), fun t ht => ?_⟩
  have ht_pos : 0 < t ^ rhoExp := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _
  by_cases hst : s ≤ t
  · have hratio : envelope X t / t ^ rhoExp ≤ envelope X s / s ^ rhoExp := by
      apply le_of_not_gt
      intro hincrease
      obtain ⟨r, hr, _, hrecord⟩ := Many.exists_isRecord_of_lt X hM hs hst hincrease
      exact hS (hcond r ((le_max_right 1 s₀).trans hr.le) hrecord)
    exact (div_le_iff₀ ht_pos).mp (hratio.trans (le_max_right _ _))
  · have hρ : 0 ≤ rhoExp := by norm_num [rhoExp]
    have henv_nonneg : 0 ≤ envelope X s :=
      (Real.rpow_nonneg (zero_le_one.trans hs) _).trans (trialScale_envelope X hs).2.1
    calc
      envelope X t ≤ envelope X s := envelope_mono_of_one_le X ht (le_of_not_ge hst)
      _ ≤ envelope X s * t ^ rhoExp := le_mul_of_one_le_right henv_nonneg (Real.one_le_rpow ht hρ)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le

end FPPFluctuations.Slab
