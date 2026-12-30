/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.PowFluc.Chart
import LeanPool.FPPFluctuations.Lattice.PowFluc.Moments
import LeanPool.FPPFluctuations.Lattice.PowFluc.Scale
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-!
# Power-scale fluctuations in planar lattice first-passage percolation

The tangent lower bound from Theorem A controls the real-length scales.
Combining the envelope bound with the lattice-scale tail yields Theorem B of
`power.tex` (lines 99–105 and 756–758) and the real-length bounds used by
`intrinsic.tex` (lines 171–175) and `regularity.tex` (lines 156–158).
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

/-- Theorem B, conditional on Theorem A and the lattice-scale tail estimate. -/
theorem pow_fluctuations_of_atom_lt_half_of_inputs
    (h_pow_shape_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p c α C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
          (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
            c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
          IsC1HolderOnCircle μ α ∧
          (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
          (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
            ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α))
    (h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p c C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      (∀ z : Vertex 1, z ≠ 0 →
        (∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) <
              |(passageTime ω 0 z : ℝ) - μ.val (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) ^ 2) ∧
        (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤
          C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) := by
  obtain ⟨p, c, α, _, hp, hc, _, _, _, htangent, hC1, _, _⟩ :=
    h_pow_shape_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨A, hA, hscales⟩ := powFluc_scales_of_tangent μ p c α hp hc hC1 htangent
  obtain ⟨B, hB, hscTail⟩ := h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half
    F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hmoments⟩ := powFluc_moments_of_tail P
  let β := (1 : ℝ) / 2 - 1 / (4 * p - 2)
  have hβ : 0 ≤ β := by
    dsimp [β]
    have h := (powFluc_exponent p hp).2.1
    linarith only [h]
  refine ⟨p, c, K * (B * A), hp, hc, mul_pos (zero_lt_one.trans_le hK) (mul_pos hB hA),
    htangent, ?_⟩
  intro z hz
  obtain ⟨n, y, hn, hy, hnlen, htransport⟩ := powFluc_chart_tail hP hμ z hz
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let t : ℝ := (y : ℝ) / n
  have ht : |t| ≤ 1 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀, one_mul]
    exact hy
  have hy₂ : |(y : ℝ)| ≤ 2 * n := by linarith only [hy, hn₁]
  let R := ‖point z‖ ^ β
  let b := (B * A) * R
  have hb : 0 < b := mul_pos (mul_pos hB hA) (Real.rpow_pos_of_pos (hn₀.trans_le hnlen) _)
  have htail (x : ℝ) (hx : 1 ≤ x) :
      P {ω | b * x ^ 2 < |(passageTime ω 0 z : ℝ) - μ.val (point z)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
    rw [htransport, norm_point_vtx_eq_mul_slopeCost μ n hn y]
    have hscale : envelopeB μ (1 / 10) 1 n t ≤ A * R :=
      (hscales t ht n hn₁).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn₀.le hnlen hβ) hA.le)
    have hthreshold : B * x ^ 2 * envelopeB μ (1 / 10) 1 n t ≤ b * x ^ 2 := by
      calc
        _ ≤ B * x ^ 2 * (A * R) := mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = _ := by dsimp only [b]; ring
    exact (measure_mono (fun _ hω => hthreshold.trans_lt hω)).trans (hscTail n hn y hy₂ x hx)
  obtain ⟨hvar, hmean⟩ := hmoments (measurable_passageTime_real 0 z) hb htail
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hKx : b * x ^ 2 ≤ (K * b) * x ^ 2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb.le hK) (sq_nonneg _)
    have hthreshold : (K * b) * x ^ 2 = K * (B * A) * x ^ 2 * R := by dsimp only [b]; ring
    exact (measure_mono (fun _ hω => hKx.trans_lt (hthreshold.trans_lt hω))).trans (htail x hx)
  · simpa only [b, mul_assoc] using hvar
  · simpa only [b, mul_assoc] using hmean

/-- A real-length power bound for the basic scale, conditional on Theorem A. -/
theorem pow_scaleR_le_rpow_of_atom_lt_half_of_inputs
    (h_pow_shape_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p c α C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
          (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
            c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
          IsC1HolderOnCircle μ α ∧
          (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
          (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
            ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ) := by
  obtain ⟨p, c, α, _, hp, hc, _, _, _, htangent, hC1, _, _⟩ :=
    h_pow_shape_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨C, hC, hscales⟩ := powFluc_scales_of_tangent μ p c α hp hc hC1 htangent
  obtain ⟨hξ, hξ₁, _⟩ := powFluc_exponent p hp
  exact ⟨C, 1 / (4 * p - 2), hC, hξ, hξ₁, fun t ht r hr => (hscales t ht r hr).1⟩

/-- A real-length power bound for the envelope, conditional on Theorem A. -/
theorem pow_scaleB_le_rpow_of_atom_lt_half_of_inputs
    (h_pow_shape_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p c α C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
          (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
            c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
          IsC1HolderOnCircle μ α ∧
          (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
          (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
            ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
        envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ) := by
  obtain ⟨p, c, α, _, hp, hc, _, _, _, htangent, hC1, _, _⟩ :=
    h_pow_shape_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨C, hC, hscales⟩ := powFluc_scales_of_tangent μ p c α hp hc hC1 htangent
  obtain ⟨hξ, hξ₁, _⟩ := powFluc_exponent p hp
  exact ⟨C, 1 / (4 * p - 2), hC, hξ, hξ₁, fun t ht r hr => (hscales t ht r hr).2⟩

end FPPLattice
