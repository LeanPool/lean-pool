/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ProbabilityVariation
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Conditioning variation -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PathLaws

/-- Conditioning on an event changes a probability law by the mass of its complement
in total variation, as in Dauvergne–Virág, Theorem 7.2, equation (64). -/
theorem totalVariation_cond_sub_div_two_eq_compl
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {G : Set Ω} (hG : MeasurableSet G) (hpos : Q G ≠ 0) :
    (((Q[|G]).toSignedMeasure - Q.toSignedMeasure).totalVariation univ) / 2 = Q Gᶜ := by
  let : IsProbabilityMeasure Q[|G] := cond_isProbabilityMeasure hpos
  let P : ProbabilityMeasure Ω := ⟨Q[|G], inferInstance⟩
  let R : ProbabilityMeasure Ω := ⟨Q, inferInstance⟩
  -- The law of total probability bounds the difference on each event.
  have hbound (A : Set Ω) (hA : MeasurableSet A) :
      ENNReal.ofReal |(Q[|G] A).toReal - (Q A).toReal| ≤ Q Gᶜ := by
    have hm := cond_add_cond_compl_eq (t := A) hG Q
    have hm' := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at hm'
    have hg := measureReal_add_measureReal_compl (μ := Q) hG
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hg
    have hp : (Q[|G] A).toReal ≤ 1 := measureReal_le_one
    have hp0 : 0 ≤ (Q[|G] A).toReal := ENNReal.toReal_nonneg
    have hc : (Q[|Gᶜ] A).toReal ≤ 1 := measureReal_le_one
    have hc0 : 0 ≤ (Q[|Gᶜ] A).toReal := ENNReal.toReal_nonneg
    have hg0 : 0 ≤ (Q G).toReal := ENNReal.toReal_nonneg
    have hgc0 : 0 ≤ (Q Gᶜ).toReal := ENNReal.toReal_nonneg
    have habs : |(Q[|G] A).toReal - (Q A).toReal| ≤ (Q Gᶜ).toReal := by
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hp0 hgc0, mul_nonneg hc0 hgc0,
        mul_nonneg (sub_nonneg.mpr hp) hgc0, mul_nonneg (sub_nonneg.mpr hc) hgc0]
    exact (ENNReal.ofReal_le_ofReal habs).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hu : (((Q[|G]).toSignedMeasure - Q.toSignedMeasure).totalVariation univ) / 2 ≤ Q Gᶜ := by
    exact totalVariation_sub_div_two_le_of_apply_bound P R (Q Gᶜ) hbound
  -- On the conditioning event and its complement the signed masses have equal norms.
  let s := (Q[|G]).toSignedMeasure - Q.toSignedMeasure
  have hself : Q[|G] G = 1 := cond_apply_self hpos (measure_ne_top _ _)
  have hcomp : Q[|G] Gᶜ = 0 := by simp [cond_apply hG]
  have hg := measureReal_add_measureReal_compl (μ := Q) hG
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hg
  have hsG : ‖s G‖ₑ = Q Gᶜ := by
    rw [show s G = (Q[|G] G).toReal - (Q G).toReal by
      simp [s, Measure.toSignedMeasure_sub_apply hG, measureReal_def]]
    rw [hself, ENNReal.toReal_one, Real.eNorm_eq_ofReal_abs]
    rw [abs_of_nonneg (by linarith [(show 0 ≤ (Q Gᶜ).toReal from ENNReal.toReal_nonneg)])]
    rw [show 1 - (Q G).toReal = (Q Gᶜ).toReal by linarith]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hsGc : ‖s Gᶜ‖ₑ = Q Gᶜ := by
    rw [show s Gᶜ = (Q[|G] Gᶜ).toReal - (Q Gᶜ).toReal by
      simp [s, Measure.toSignedMeasure_sub_apply hG.compl, measureReal_def]]
    simp [hcomp, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Add the variation bounds on the two disjoint pieces of the whole space.
  have hl : 2 * Q Gᶜ ≤ s.variation univ := by
    have h := add_le_add (s.eNorm_measure_le_variation G) (s.eNorm_measure_le_variation Gᶜ)
    rw [hsG, hsGc, ← measure_union disjoint_compl_right hG.compl, union_compl_self] at h
    simpa [two_mul] using h
  apply le_antisymm hu
  rw [SignedMeasure.totalVariation_eq_variation]
  exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2 (by simpa [mul_comm] using hl)

end PathLaws
