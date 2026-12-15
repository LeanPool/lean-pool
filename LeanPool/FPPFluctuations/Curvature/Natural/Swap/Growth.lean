/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Envelope comparison and intrinsic growth on bounded slope charts
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance FPPLattice

/-- The envelope is bounded by the intrinsic scale on a bounded slope chart (pl:2131, 2237). -/
theorem envelopeB_le_mul_scaleR_of_inputs
    (h_int_envelope_le_scaleR_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
            (_hU : UsefulLaw F)
            (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
            (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
              envelopeB μ (1 / 10) 1 s t ≤
                C * scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t := by
  obtain ⟨C, hC, hcompare⟩ := h_int_envelope_le_scaleR_of_useful F hF.exp_moment hF P hP μ hμ
  obtain ⟨B, hB, hrec⟩ := envelopeB_reciprocal μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) (by norm_num : (0 : ℝ) < 1 / 10) K
  have hB₀ := zero_lt_one.trans_le hB
  have hB₂ : 1 ≤ B * B := one_le_mul_of_one_le_of_one_le hB hB
  refine ⟨B * C * B, by positivity, ?_⟩
  intro t ht s hs
  by_cases h : |t| ≤ 1
  · have hR := (Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1
    calc
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t := hcompare t h s hs
      _ ≤ (B * B) * (C * scaleR μ s t) := le_mul_of_one_le_left (mul_nonneg hC.le hR.le) hB₂
      _ = _ := by ring
  · have h₁ := (lt_of_not_ge h).le
    have hu : |1 / t| ≤ 1 := by
      rw [abs_div, abs_one]
      exact div_le_one_of_le₀ h₁ (abs_nonneg t)
    have hlo : 1 / K ≤ |t| := (div_le_one_of_le₀ hK (zero_le_one.trans hK)).trans h₁
    have hrec' := hrec t hlo ht 1 s zero_lt_one hs
    have hR := hrec'.2.1
    rw [scaleRA_one, scaleRA_one] at hR
    calc
      envelopeB μ (1 / 10) 1 s t ≤ B * envelopeB μ (1 / 10) 1 s (1 / t) := hrec'.2.2.1
      _ ≤ B * (C * scaleR μ s (1 / t)) := mul_le_mul_of_nonneg_left (hcompare _ hu s hs) hB₀.le
      _ ≤ B * (C * (B * scaleR μ s t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hC.le) hB₀.le
      _ = _ := by ring

/-- The length ratios and the quarter-power lower bound on a bounded slope chart (pl:1822, 2237). -/
theorem scaleR_growth_of_inputs
    (h_int_envelope_le_scaleR_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
            (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
            (_hU : UsefulLaw F)
            (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
            (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
              envelopeB μ (1 / 10) 1 s t ≤
                C * scaleR μ s t)
    (h_le_mul_scaleR_mul_envelopeB_pow_three :
      ∀ (F : Measure ℝ≥0)
            [_instF : IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP
              : IsProbabilityMeasure P]
            (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
            (_hρ' : ρ < 1 / 3),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
              (n : ℝ) ≤ C * scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t := by
  obtain ⟨C, hC, hcompare⟩ :=
    envelopeB_le_mul_scaleR_of_inputs h_int_envelope_le_scaleR_of_useful F hF P hP μ hμ K hK
  obtain ⟨D, hD, hforce⟩ := h_le_mul_scaleR_mul_envelopeB_pow_three F hF P hP μ hμ
    (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨B, hB, hrec⟩ := envelopeB_reciprocal μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) (by norm_num : (0 : ℝ) < 1 / 10) K
  let A := D * C ^ 3
  have hA : 0 < A := by dsimp [A]; positivity
  let d := (2 * A) ^ (1 / 4 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  have hnarrow (t : ℝ) (ht : |t| ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
      s ^ (1 / 4 : ℝ) ≤ d * scaleR μ s t := by
    let n := ⌊s⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hs)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ := zero_lt_one.trans_le hnR
    have hns : (n : ℝ) ≤ s := Nat.floor_le (zero_le_one.trans hs)
    have hs2 : s ≤ 2 * (n : ℝ) := by
      linarith only [Nat.lt_floor_add_one s, hnR]
    have hR := (Provider.scaleR_spec μ hn₀ t).1
    have hB₁ : 0 ≤ envelopeB μ (1 / 10) 1 n t := by
      have h := scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hnR t
      rw [scaleRA_one] at h
      exact hR.le.trans h
    have hn4 : (n : ℝ) ≤ A * scaleR μ n t ^ 4 := calc
      _ ≤ D * scaleR μ n t * envelopeB μ (1 / 10) 1 n t ^ 3 := hforce n hn t ht
      _ ≤ D * scaleR μ n t * (C * scaleR μ n t) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₁ (hcompare t (ht.trans hK) n hnR) 3)
          (mul_nonneg hD.le hR.le)
      _ = _ := by dsimp [A]; ring
    have hs4 : s ≤ (2 * A) * scaleR μ n t ^ 4 := by
      rw [mul_assoc]
      exact hs2.trans (mul_le_mul_of_nonneg_left hn4 (by norm_num))
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hs) hs4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) (pow_nonneg hR.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le] at hpow
    norm_num at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (scaleR_mono μ hn₀ hns t) hd.le)
  have hB₀ := zero_lt_one.trans_le hB
  have hdb : 0 < d * B := mul_pos hd hB₀
  let c := min C⁻¹ (d * B)⁻¹
  have hc : 0 < c := lt_min (inv_pos.mpr hC) (inv_pos.mpr hdb)
  refine ⟨c, hc, ?_⟩
  intro t ht r s hr hrs
  have hs := hr.trans hrs
  have hr₀ := zero_lt_one.trans_le hr
  have hR := (Provider.scaleR_spec μ hr₀ t).1
  have hpow : 0 ≤ (s / r) ^ (1 / 10 : ℝ) := by positivity
  have henv := le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hr hrs t
  rw [scaleRA_one] at henv
  refine ⟨?_, scaleR_le_sqrt_mul μ hr₀ hrs t, ?_⟩
  · calc
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t
          = c * ((s / r) ^ (1 / 10 : ℝ) * scaleR μ r t) := mul_assoc ..
      _ ≤ C⁻¹ * ((s / r) ^ (1 / 10 : ℝ) * scaleR μ r t) :=
        mul_le_mul_of_nonneg_right (min_le_left ..) (mul_nonneg hpow hR.le)
      _ ≤ C⁻¹ * (C * scaleR μ s t) :=
        mul_le_mul_of_nonneg_left (henv.trans (hcompare t ht s hs)) (inv_nonneg.mpr hC.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  · have hlower : s ^ (1 / 4 : ℝ) ≤ (d * B) * scaleR μ s t := by
      by_cases h : |t| ≤ 1
      · have hRₛ := (Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1
        exact (hnarrow t h s hs).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd.le hB) hRₛ.le)
      · have h₁ := (lt_of_not_ge h).le
        have hu : |1 / t| ≤ 1 := by
          rw [abs_div, abs_one]
          exact div_le_one_of_le₀ h₁ (abs_nonneg t)
        have hlo : 1 / K ≤ |t| := (div_le_one_of_le₀ hK (zero_le_one.trans hK)).trans h₁
        have hrec' := (hrec t hlo ht 1 s zero_lt_one hs).2.1
        rw [scaleRA_one, scaleRA_one] at hrec'
        exact (hnarrow _ hu s hs).trans
          ((mul_le_mul_of_nonneg_left hrec' hd.le).trans_eq (mul_assoc ..).symm)
    calc
      c * s ^ (1 / 4 : ℝ) ≤ (d * B)⁻¹ * s ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
      _ ≤ (d * B)⁻¹ * ((d * B) * scaleR μ s t) :=
        mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hdb.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hdb.ne', one_mul]

end FPPCurvature
