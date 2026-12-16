/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.ScScale
import LeanPool.FPPFluctuations.Lattice.ScSwap
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD

/-!
# Scale comparisons in the wider chart

The amplitude-one scale inherits both SC-2 comparisons. The length estimates
use the reciprocal chart at the same two lengths, so no rounding enters them.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem reg_scaleR_shift (μ : PtNorm 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t t' : ℝ, |t| ≤ 2 → |t'| ≤ 2 →
      ∀ s : ℝ, 1 ≤ s →
        scaleR μ s t' ≤ C * (scaleR μ s t + Real.sqrt (s * |t' - t|)) := by
  obtain ⟨C, hC, hshift⟩ := scaleRA_shift μ
  refine ⟨C, hC, fun t t' _ _ s hs => ?_⟩
  simpa only [scaleRA_one, one_mul] using
    hshift t t' 1 s zero_lt_one (zero_lt_one.trans_le hs)

theorem reg_scaleR_reciprocal (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2 →
      ∀ s : ℝ, 1 ≤ s →
        scaleR μ s (|t|⁻¹) ≤ C * scaleR μ s t ∧ scaleR μ s t ≤ C * scaleR μ s (|t|⁻¹) := by
  obtain ⟨C, hC, hswap⟩ := scaleRA_swap μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ
      hμ)
  refine ⟨C, hC, fun t ht ht₂ s hs => ?_⟩
  have h := hswap t ht (ht₂.trans (by norm_num)) 1 s zero_lt_one (zero_lt_one.trans_le hs)
  simpa only [scaleRA_one, one_div] using h.symm

private theorem reg_scaleR_narrow_comparison (μ : PtNorm 1) {K : ℝ} (hK : 1 ≤ K)
    (hrec : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s (|t|⁻¹) ≤ K * scaleR μ s t ∧ scaleR μ s t ≤ K * scaleR μ s (|t|⁻¹))
    (t : ℝ) (ht : |t| ≤ 2) :
    ∃ u : ℝ, |u| ≤ 1 ∧ ∀ s : ℝ, 1 ≤ s →
      scaleR μ s u ≤ K * scaleR μ s t ∧ scaleR μ s t ≤ K * scaleR μ s u := by
  by_cases hn : |t| ≤ 1
  · refine ⟨t, hn, fun s hs => ?_⟩
    have h := le_mul_of_one_le_left
      (Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1.le hK
    exact ⟨h, h⟩
  · have h₁ : 1 < |t| := lt_of_not_ge hn
    refine ⟨|t|⁻¹, ?_, hrec t h₁.le ht⟩
    rw [abs_of_nonneg (inv_nonneg.mpr (abs_nonneg t))]
    exact inv_le_one_of_one_le₀ h₁.le

theorem reg_scaleR_bounds_wide_chart_of_inputs
    (h_int_scaleR_growth_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          IsC1HolderOnCircle μ (1 / 2) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
              c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_pow_scaleR_le_rpow_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
            ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
              scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ) := by
  obtain ⟨K, hK, hrec⟩ := reg_scaleR_reciprocal F hexp hatom P hP μ hμ
  obtain ⟨c₀, hc₀, hgrowth⟩ := (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).2
  obtain ⟨C₀, ξ, hC₀, hξ, hξ', hpower⟩ := h_pow_scaleR_le_rpow_of_atom_lt_half F hexp hatom P hP μ
    hμ
  have hKpos := zero_lt_one.trans_le hK
  let c := c₀ / (K * K)
  have hc : 0 < c := div_pos hc₀ (mul_pos hKpos hKpos)
  have hcK : c * K * K = c₀ := by
    rw [mul_assoc, show c = c₀ / (K * K) from rfl, div_mul_cancel₀ _ (mul_pos hKpos hKpos).ne']
  have hcK' : c * K ≤ c₀ := by
    rw [← hcK]
    exact le_mul_of_one_le_right (mul_nonneg hc.le hKpos.le) hK
  refine ⟨c, K * C₀, ξ, hc, mul_pos hKpos hC₀, hξ, hξ', ?_⟩
  intro t ht r s hr hrs
  obtain ⟨u, hu, hcompare⟩ := reg_scaleR_narrow_comparison μ hK hrec t ht
  have hs := hr.trans hrs
  obtain ⟨hratio, _, hlower⟩ := hgrowth u hu r s hr hrs
  have hpow : 0 ≤ (s / r) ^ (1 / 10 : ℝ) := by positivity
  have hlower' : c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t := by
    apply (le_of_mul_le_mul_left _ hKpos)
    calc
      K * (c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
          ≤ K * (c * (s / r) ^ (1 / 10 : ℝ) * (K * scaleR μ r u)) := by
            gcongr
            exact (hcompare r hr).2
      _ = c₀ * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r u := by
        rw [← hcK]
        ring
      _ ≤ scaleR μ s u := hratio
      _ ≤ K * scaleR μ s t := (hcompare s hs).1
  refine ⟨hlower', scaleR_le_sqrt_mul μ (zero_lt_one.trans_le hr) hrs t, ?_, ?_⟩
  · apply (le_of_mul_le_mul_left _ hKpos)
    calc
      K * (c * s ^ (1 / 4 : ℝ)) = (c * K) * s ^ (1 / 4 : ℝ) := by ring
      _ ≤ c₀ * s ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcK' (by positivity)
      _ ≤ scaleR μ s u := hlower
      _ ≤ K * scaleR μ s t := (hcompare s hs).1
  · calc
      scaleR μ s t ≤ K * scaleR μ s u := (hcompare s hs).2
      _ ≤ K * (C₀ * s ^ ((1 : ℝ) / 2 - ξ)) := mul_le_mul_of_nonneg_left (hpower u hu s hs) hKpos.le
      _ = K * C₀ * s ^ ((1 : ℝ) / 2 - ξ) := (mul_assoc ..).symm

end FPPLattice
