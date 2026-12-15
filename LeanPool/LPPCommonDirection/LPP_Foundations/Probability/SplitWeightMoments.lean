/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Consequences of separate weight moments

The negative- and positive-part assumptions imply an absolute moment above two and the weaker
one-sided moments used by the other libraries. These are consequences of assumptions (A2) and
(A3) in Section 2 of the common-direction paper.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace LPPStatements

private theorem rpow_le_one_add_rpow {x q p : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hqp : q ≤ p) : x ^ q ≤ 1 + x ^ p := by
  -- Below one use the nonnegative exponent; above one use the exponent ordering.
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hq).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx p))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hqp).trans
      (le_add_of_nonneg_left (by norm_num))

/-- A finite higher moment of a continuous nonnegative function gives every lower nonnegative
moment under a probability measure. -/
private theorem lintegral_ofReal_rpow_lt_top_of_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) < ∞) :
    (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) < ∞ := by
  have hp_nonneg : 0 ≤ p := le_trans hq hqp
  -- Measurability lets the later integral split into its constant and moment terms.
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (f x ^ p)) :=
    ENNReal.measurable_ofReal.comp
      (hf.rpow_const (fun _ => Or.inr hp_nonneg)).measurable
  -- Bound the lower power pointwise by one plus the known higher power.
  have hpoint (x : ℝ) : ENNReal.ofReal (f x ^ q) ≤
      1 + ENNReal.ofReal (f x ^ p) := by
    calc
      ENNReal.ofReal (f x ^ q) ≤ ENNReal.ofReal (1 + f x ^ p) :=
        ENNReal.ofReal_le_ofReal
          (rpow_le_one_add_rpow (hf_nonneg x) hq hqp)
      _ = 1 + ENNReal.ofReal (f x ^ p) := by
        rw [ENNReal.ofReal_add (by norm_num)
          (Real.rpow_nonneg (hf_nonneg x) p)]
        norm_num
  -- Integrate this bound and use the unit total mass.
  calc
    (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) ≤
        ∫⁻ x, (1 + ENNReal.ofReal (f x ^ p)) ∂μ := lintegral_mono hpoint
    _ = 1 + ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
      rw [lintegral_add_right (fun _ : ℝ => (1 : ℝ≥0∞)) hmeas]
      simp only [lintegral_one, measure_univ]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨by simp, hp⟩

/-- Assumptions (A2) and (A3) give a finite absolute moment above order two by taking a common
exponent strictly between two and the two available exponents. Source: Section 2, assumptions
(A2)–(A3) and Remark `rk:assumptions` of the common-direction paper. -/
theorem has_absolute_moment_above_two_of_part_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4) :
    HasAbsoluteMomentAbove μ 2 := by
  obtain ⟨pneg, hpneg, hmomentneg⟩ := hneg
  obtain ⟨ppos, hppos, hmomentpos⟩ := hpos
  -- Choose a common exponent between two and both given exponents.
  have hppos2 : 2 < ppos := by linarith
  have hmin : 2 < min pneg ppos := lt_min_iff.mpr ⟨hpneg, hppos2⟩
  let q : ℝ := (2 + min pneg ppos) / 2
  have hq : 2 < q := by dsimp [q]; linarith
  have hqneg : q < pneg := by
    dsimp [q]
    have hle : min pneg ppos ≤ pneg := min_le_left _ _
    linarith
  have hqpos : q < ppos := by
    dsimp [q]
    have hle : min pneg ppos ≤ ppos := min_le_right _ _
    linarith
  have hq_nonneg : 0 ≤ q := le_trans (by norm_num) hq.le
  -- Lower both part exponents to the common exponent q.
  have hnegq : (∫⁻ t, ENNReal.ofReal ((max (-t) 0) ^ q) ∂μ) < ∞ :=
    lintegral_ofReal_rpow_lt_top_of_le μ (fun t => max (-t) 0)
      (continuous_id.neg.max continuous_const) (fun t => le_max_right (-t) 0)
      hq_nonneg hqneg.le hmomentneg
  have hposq : (∫⁻ t, ENNReal.ofReal ((max t 0) ^ q) ∂μ) < ∞ :=
    lintegral_ofReal_rpow_lt_top_of_le μ (fun t => max t 0)
      (continuous_id.max continuous_const) (fun t => le_max_right t 0)
      hq_nonneg hqpos.le hmomentpos
  have hpos_meas : Measurable (fun t : ℝ =>
      ENNReal.ofReal ((max t 0) ^ q)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_id.max continuous_const).rpow_const
        (fun _ => Or.inr hq_nonneg)).measurable)
  -- Split |t| into its positive and negative parts before combining the integrals.
  have habs_point (t : ℝ) : ENNReal.ofReal (|t| ^ q) ≤
      ENNReal.ofReal ((max t 0) ^ q) + ENNReal.ofReal ((max (-t) 0) ^ q) := by
    have hreal : |t| ^ q ≤ (max t 0) ^ q + (max (-t) 0) ^ q := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
        simp [Real.zero_rpow (ne_of_gt (lt_trans (by norm_num) hq))]
      · rw [abs_of_nonpos ht, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
        simp [Real.zero_rpow (ne_of_gt (lt_trans (by norm_num) hq))]
    calc
      ENNReal.ofReal (|t| ^ q) ≤
          ENNReal.ofReal ((max t 0) ^ q + (max (-t) 0) ^ q) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ((max t 0) ^ q) + ENNReal.ofReal ((max (-t) 0) ^ q) :=
        ENNReal.ofReal_add (Real.rpow_nonneg (le_max_right t 0) q)
          (Real.rpow_nonneg (le_max_right (-t) 0) q)
  have habs_moment : (∫⁻ t, ENNReal.ofReal (|t| ^ q) ∂μ) < ∞ := by
    calc
      (∫⁻ t, ENNReal.ofReal (|t| ^ q) ∂μ) ≤
          ∫⁻ t, (ENNReal.ofReal ((max t 0) ^ q) +
            ENNReal.ofReal ((max (-t) 0) ^ q)) ∂μ := lintegral_mono habs_point
      _ = (∫⁻ t, ENNReal.ofReal ((max t 0) ^ q) ∂μ) +
            ∫⁻ t, ENNReal.ofReal ((max (-t) 0) ^ q) ∂μ :=
        lintegral_add_left hpos_meas _
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hposq, hnegq⟩
  exact ⟨q, hq, habs_moment⟩

/-- The negative-part moment above order two from (A2) remains available above order one.
Source: Section 2, assumption (A2) and Remark `rk:assumptions` of the common-direction paper. -/
theorem has_negative_part_moment_above_one_of_above_two
    (μ : Measure ℝ) (hneg : HasNegativePartMomentAbove μ 2) :
    HasNegativePartMomentAbove μ 1 := by
  obtain ⟨q, hq, hmoment⟩ := hneg
  exact ⟨q, by linarith, hmoment⟩

/-- The positive-part moment above order four from (A3) remains available above order two.
Source: Section 2, assumption (A3) and Remark `rk:assumptions` of the common-direction paper. -/
theorem has_positive_part_moment_above_two_of_above_four
    (μ : Measure ℝ) (hpos : HasPositivePartMomentAbove μ 4) :
    HasPositivePartMomentAbove μ 2 := by
  obtain ⟨q, hq, hmoment⟩ := hpos
  exact ⟨q, by linarith, hmoment⟩

end LPPStatements
