/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! # CH central acceptance low tail -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- Auxiliary calculation for Corwin–Hammond Lemma 5.17, (50)–(51).
The acceptance readout is determined by the exterior join heights. In the
physical application of Lemma 5.15, `μ` is `B*` and the normalized law `P`
is `B′`. Lemma 5.16 supplies `hgood`. The bad-event integral bound is the
displayed comparison in (51). The proof derives `ε ^ 2 < Z` from the good
event, checks the normalization, and obtains the final strict bound. -/
theorem ch_central_acceptance_low_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ℝ≥0∞) (ha : Measurable a) (ha_le : ∀ x, a x ≤ 1)
    (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hgood : ε < μ {x | ε < a x}) :
    let Z : ℝ≥0∞ := ∫⁻ x, a x ∂μ
    let P := μ.withDensity (fun x => Z⁻¹ * a x)
    ε ^ 2 < Z ∧ P Set.univ = 1 ∧ P {x | a x ≤ ε ^ 3} < ε := by
  let Z : ℝ≥0∞ := ∫⁻ x, a x ∂μ
  let P : Measure Ω := μ.withDensity (fun x => Z⁻¹ * a x)
  have hgood_meas : MeasurableSet {x | ε < a x} := measurableSet_lt measurable_const ha
  have hbad_meas : MeasurableSet {x | a x ≤ ε ^ 3} := measurableSet_le ha measurable_const
  have hZ_le : Z ≤ 1 := by
    dsimp only [Z]
    calc
      (∫⁻ x, a x ∂μ) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => ha_le x
      _ = 1 := by simp
  have hZ_lower : ε * μ {x | ε < a x} ≤ Z := by
    dsimp only [Z]
    calc
      ε * μ {x | ε < a x} = ∫⁻ x in {x | ε < a x}, ε ∂μ :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in {x | ε < a x}, a x ∂μ :=
        setLIntegral_mono' hgood_meas fun _ hx => hx.le
      _ ≤ ∫⁻ x, a x ∂μ := setLIntegral_le_lintegral _ _
  have hε_ne_top : ε ≠ ⊤ := ne_top_of_lt (hε1.trans ENNReal.one_lt_top)
  have hZ : ε ^ 2 < Z := by
    have hmul : ε * ε < ε * μ {x | ε < a x} :=
      ENNReal.mul_lt_mul_right hε0.ne' hε_ne_top hgood
    simpa [pow_two] using hmul.trans_le hZ_lower
  have hZ_ne_top : Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ_le
  have hZ_ne_zero : Z ≠ 0 := (bot_le.trans_lt hZ).ne'
  have hmass : P Set.univ = 1 := by
    change (μ.withDensity (fun x => Z⁻¹ * a x)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [lintegral_const_mul _ ha]
    change Z⁻¹ * Z = 1
    rw [ENNReal.inv_mul_cancel hZ_ne_zero hZ_ne_top]
  have hbad : P {x | a x ≤ ε ^ 3} < ε := by
    change (μ.withDensity (fun x => Z⁻¹ * a x)) {x | a x ≤ ε ^ 3} < ε
    rw [withDensity_apply _ hbad_meas]
    have hbad_bound : (∫⁻ x in {x | a x ≤ ε ^ 3}, Z⁻¹ * a x ∂μ) ≤ Z⁻¹ * ε ^ 3 := by
      calc
        (∫⁻ x in {x | a x ≤ ε ^ 3}, Z⁻¹ * a x ∂μ) ≤
            ∫⁻ x in {x | a x ≤ ε ^ 3}, Z⁻¹ * ε ^ 3 ∂μ :=
          setLIntegral_mono' hbad_meas fun _ hx => mul_le_mul_right hx _
        _ = (Z⁻¹ * ε ^ 3) * μ {x | a x ≤ ε ^ 3} := setLIntegral_const _ _
        _ ≤ (Z⁻¹ * ε ^ 3) * 1 := mul_le_mul_right prob_le_one _
        _ = Z⁻¹ * ε ^ 3 := mul_one _
    have hquot : Z⁻¹ * ε ^ 3 < ε := by
      rw [mul_comm, ← div_eq_mul_inv]
      apply ENNReal.div_lt_of_lt_mul
      rw [show ε ^ 3 = ε * ε ^ 2 by ring]
      exact ENNReal.mul_lt_mul_right hε0.ne' hε_ne_top hZ
    exact hbad_bound.trans_lt hquot
  exact ⟨hZ, hmass, hbad⟩

end PathLaws.DL
