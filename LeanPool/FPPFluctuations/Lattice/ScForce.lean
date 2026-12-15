/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScForce.Heavy
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.ScForce.Covariance
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
# The product bound from heavy tube coordinates

The lower bound in `scales.tex`, lines 624–636, follows by comparing the
summed covariance lower bound with the rounded variance estimate.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

private theorem scForce_product_of_count_bound {n a C D w Q R : ℝ} (hn : 0 < n)
    (hC : 0 < C) (hD : 0 < D) (hw : w ≤ Q * R)
    (h : (a * n) ^ 2 ≤ C * n * w * (D * Q) ^ 2) :
    (a ^ 2 / (C * D ^ 2)) * n ≤ R * Q ^ 3 := by
  have hCD : 0 < C * D ^ 2 := mul_pos hC (sq_pos_of_pos hD)
  have hscaled : n * (a ^ 2 * n) ≤ n * ((C * D ^ 2) * (R * Q ^ 3)) := calc
    _ = (a * n) ^ 2 := by ring
    _ ≤ C * n * w * (D * Q) ^ 2 := h
    _ ≤ C * n * (Q * R) * (D * Q) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hn.le)) (sq_nonneg _)
    _ = _ := by ring
  have hc := (mul_le_mul_iff_right₀ hn).mp hscaled
  rw [div_mul_eq_mul_div, div_le_iff₀ hCD, mul_comm (R * Q ^ 3)]
  exact hc

/-- Heavy coordinates in the tube force the product lower bound at every bounded slope. -/
theorem scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half_of_inputs
    (h_sc_tube_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ)
        (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
          ENNReal.ofReal (3 / 4) ≤ P {ω | ∀ γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) *
            t))),
            walkCost ω γ = passageTime ω 0 (vtx n (round ((n : ℝ) * t))) →
            ∀ q ∈ γ.support, 0 ≤ q.1 → q.1 ≤ n →
              |(q.2 0 : ℝ) - t * q.1| ≤ C₀ * scWidth μ n t (envelopeB μ ρ 1 n t)})
    (h_evariance_passageTime_round_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ)
        (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n →
          MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
            evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * envelopeB μ ρ 1 n t) ^ 2))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 3) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3 := by
  have hρ₂ : ρ < 1 / 2 := hρ'.trans (by norm_num)
  obtain ⟨v, hv, _, θ, c₁, C₁, hθ, hc₁, hC₁, hfew⟩ :=
    exists_strictComparison_of_atom_lt_half F hexp hatom
  obtain ⟨b, C, hb, hC, n₀, hn₀, hheavy⟩ :=
    sc_exists_tube_heavy_edges_of_fewHeavy_of_inputs h_sc_tube_of_atom_lt_half
      F hexp hatom P hP μ hμ ρ hρ hρ₂ v θ c₁ C₁ hθ hc₁ hC₁ (hfew P hP).1
  obtain ⟨D, hD, hmoment⟩ :=
    h_evariance_passageTime_round_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ₂
  let mid : ℝ≥0 := (v + minWeight F) / 2
  let k := ((v : ℝ) - (minWeight F : ℝ)) / 2 * (F (Iic mid)).toReal
  have hv' : (minWeight F : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hmid : minWeight F < mid := by
    apply NNReal.coe_lt_coe.mp
    change (minWeight F : ℝ) < ((v + minWeight F) / 2 : ℝ≥0)
    push_cast
    linarith only [hv']
  have hk : 0 < k := mul_pos (div_pos (sub_pos.mpr hv') (by norm_num))
    (reg_measure_Iic_pos_of_minWeight_lt F hmid)
  let a := k * b / 2
  have ha : 0 < a := div_pos (mul_pos hk hb) (by norm_num)
  refine ⟨a ^ 2 / (C * D ^ 2), div_pos (sq_pos_of_pos ha) (mul_pos hC (sq_pos_of_pos hD)),
    n₀, ?_⟩
  intro n hn t ht
  have hn₁ := hn₀.trans hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hnP : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  let R := scaleR μ n t
  let Q := envelopeB μ ρ 1 n t
  let w := scWidth μ n t Q
  let z := vtx n (round ((n : ℝ) * t))
  let T (ω : Config 1) : ℝ := passageTime ω 0 z
  obtain ⟨E, hE, hcount⟩ := hheavy t ht n hn
  obtain ⟨hT, hvar⟩ := hmoment t ht n hn₁
  have hTvar : variance T P ≤ (D * Q) ^ 2 := by
    change evariance T P ≤ ENNReal.ofReal ((D * Q) ^ 2) at hvar
    rw [← ofReal_variance hT] at hvar
    have h := ENNReal.toReal_le_of_le_ofReal (sq_nonneg (D * Q)) hvar
    simpa only [ENNReal.toReal_ofReal (variance_nonneg _ _)] using h
  have hvarLower := scForce_sq_count_le_card_mul_variance F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP v hv z E
    (b * n) (mul_nonneg hb.le (Nat.cast_nonneg _)) hT hcount
  change (k * (b * n / 2)) ^ 2 ≤ (E.card : ℝ) * variance T P at hvarLower
  have h : (a * n) ^ 2 ≤ C * n * w * (D * Q) ^ 2 := calc
    _ = (k * (b * n / 2)) ^ 2 := by dsimp [a]; ring
    _ ≤ (E.card : ℝ) * variance T P := hvarLower
    _ ≤ _ := mul_le_mul hE hTvar (variance_nonneg _ _)
      ((Nat.cast_nonneg E.card).trans hE)
  obtain ⟨hR, heqR⟩ := scaleR_spec μ hnP t
  have hRQ : R ≤ Q := by
    simpa only [scaleRA_one] using scaleRA_le_envelopeB μ hρ zero_lt_one hnR t
  have hQ := hR.trans_le hRQ
  obtain ⟨hw, heqw⟩ := scWidth_spec μ hnP hQ t
  exact scForce_product_of_count_bound hnP hC hD
    (sq_le_and_le_mul_of_secondDiff_eq μ hnP hR hRQ hw heqR heqw).2 h

end FPPLattice

end
