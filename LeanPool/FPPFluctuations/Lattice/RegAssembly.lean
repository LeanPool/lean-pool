/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import LeanPool.FPPFluctuations.Lattice.RegAssembly.Chart
import LeanPool.FPPFluctuations.Lattice.RegAssembly.Positive
import LeanPool.FPPFluctuations.Lattice.RegAssembly.Shape
import LeanPool.FPPFluctuations.Lattice.RegInputs
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD

/-!
# Assembly of the variance and shape conclusions in regularity.tex

The two providers take the published upstream results as explicit inputs.
The finite-displacement argument and the conversion from scale growth to
shape regularity are proved in the supporting modules.
-/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem regAssembly_sq_ofReal_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (b ^ 2) :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hab 2)

private theorem regAssembly_finite_lower {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hatom : F {minWeight F} < 1 / 2) {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (α : ℝ) (S : Finset (Vertex 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, z ≠ 0 →
      ENNReal.ofReal ((c * ‖point z‖ ^ α) ^ 2) ≤
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun z hz => (Finset.notMem_empty z hz).elim⟩
  | @insert z S _ ih =>
    obtain ⟨c, hc, hS⟩ := ih
    by_cases hz : z = 0
    · refine ⟨c, hc, fun y hy hy₀ => hS y ?_ hy₀⟩
      exact (Finset.mem_insert.1 hy).resolve_left (fun h => hy₀ (h.trans hz))
    have hv := regAssembly_evariance_pos hatom hP hz
    let V := min 1 (evariance (fun ω => (passageTime ω 0 z : ℝ)) P)
    have hV : 0 < V := lt_min zero_lt_one hv
    have hVtop : V ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
    let b := Real.sqrt V.toReal / ‖point z‖ ^ α
    obtain ⟨n, _, hn, _, hlen, _, _⟩ := regAssembly_chart_endpoint hP hz
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnorm : 0 < ‖point z‖ ^ α := Real.rpow_pos_of_pos (hnpos.trans_le hlen) _
    have hb : 0 < b := div_pos (Real.sqrt_pos.2 (ENNReal.toReal_pos hV.ne' hVtop)) hnorm
    have hbvar : ENNReal.ofReal ((b * ‖point z‖ ^ α) ^ 2) ≤
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P := by
      rw [show b * ‖point z‖ ^ α = Real.sqrt V.toReal from div_mul_cancel₀ _ hnorm.ne',
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hVtop]
      exact min_le_right _ _
    refine ⟨min b c, lt_min hb hc, fun y hy hy₀ => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (regAssembly_sq_ofReal_le (by positivity)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hnorm.le)).trans hbvar
    · exact (regAssembly_sq_ofReal_le (by positivity)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))).trans
          (hS y hy hy₀)

/-- A-L1D, conditional on the published intrinsic, power and regularity gain estimates. -/
theorem Provider.evariance_passageTime_rpow_bounds_of_atom_lt_half_of_inputs
    (h_passageTime_scaleR_bounds_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})
    (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_pow_fluctuations_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
              C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))))
    (h_exists_reg_scaleR_gt_quarter_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ β c : ℝ, (1 / 4 : ℝ) < β ∧ β < 1 / 3 ∧ 0 < c ∧
          ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → c * s ^ β ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
      ENNReal.ofReal ((c * ‖point z‖ ^ ((1 : ℝ) / 4 + ε)) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - ε)) ^ 2) := by
  obtain ⟨c₀, _, hc₀, _, N, hchart⟩ := reg_passageTime_scaleR_bounds_wide_chart_of_inputs
    h_passageTime_scaleR_bounds_of_atom_lt_half h_int_scaleR_growth_and_isC1HolderOnCircle
    F hexp hatom P hP μ hμ
  obtain ⟨p, _, C, hp, _, hC, _, hupper⟩ := h_pow_fluctuations_of_atom_lt_half F hexp hatom P hP μ
    hμ
  obtain ⟨β, a, hβ, _, ha, hgrowth⟩ :=
    h_exists_reg_scaleR_gt_quarter_of_atom_lt_half F hexp hatom P hP μ hμ
  let ξ : ℝ := 1 / (4 * p - 2)
  have hξ : 0 < ξ := one_div_pos.mpr (by linarith only [hp])
  have hmin : 0 < min (β - 1 / 4) ξ := lt_min (sub_pos.mpr hβ) hξ
  let ε := min (β - 1 / 4) ξ / 2
  have hε : 0 < ε := half_pos hmin
  have hεmin : ε ≤ min (β - 1 / 4) ξ := half_le_self hmin.le
  let α : ℝ := 1 / 4 + ε
  have hα : 0 ≤ α := by dsimp [α]; linarith only [hε]
  have hαβ : α ≤ β := by
    have h := hεmin.trans (min_le_left (β - 1 / 4) ξ)
    dsimp [α]
    linarith only [h]
  let K := Real.sqrt 2 ^ α
  have hK : 0 < K := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by norm_num)) _
  let b := c₀ * a / K
  have hb : 0 < b := div_pos (mul_pos hc₀ ha) hK
  obtain ⟨d, hd, hsmall⟩ := regAssembly_finite_lower hatom hP α (latticeBall 1 (Real.sqrt 2 * N))
  let c := min b d
  have hc : 0 < c := lt_min hb hd
  refine ⟨ε, hε, c, C, hc, hC, fun z hz => ?_⟩
  obtain ⟨n, y, hn, hy, hnle, hnorm, hlaw⟩ := regAssembly_chart_endpoint hP hz
  constructor
  · by_cases hN : N ≤ n
    · obtain ⟨t, ht, hround⟩ := regAssembly_exact_round n hn y hy
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hvar := (hchart t (ht.trans (by norm_num)) n hN).2.1
      rw [hround, ← hlaw.evariance_eq] at hvar
      refine (regAssembly_sq_ofReal_le (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _))
        ?_).trans hvar
      calc
        c * ‖point z‖ ^ α ≤ b * (Real.sqrt 2 * n) ^ α :=
          mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow (norm_nonneg _) hnorm hα)
            (Real.rpow_nonneg (norm_nonneg _) _) hb.le
        _ = (c₀ * a) * (n : ℝ) ^ α := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (Nat.cast_nonneg _), ← mul_assoc,
            show b * Real.sqrt 2 ^ α = c₀ * a from div_mul_cancel₀ _ hK.ne']
        _ ≤ c₀ * (a * (n : ℝ) ^ β) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hαβ)
            (mul_pos hc₀ ha).le
        _ ≤ c₀ * scaleR μ n t := mul_le_mul_of_nonneg_left (hgrowth t ht n hn₁) hc₀.le
    · have hsmall' : z ∈ latticeBall 1 (Real.sqrt 2 * N) := mem_latticeBall.2
        (hnorm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hN))
          (Real.sqrt_nonneg _)))
      exact (regAssembly_sq_ofReal_le (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))).trans
          (hsmall z hsmall' hz)
  · have hz₁ : 1 ≤ ‖point z‖ := (by exact_mod_cast hn : (1 : ℝ) ≤ n).trans hnle
    have hεξ : ε ≤ 1 / (4 * p - 2) := hεmin.trans (min_le_right _ _)
    refine (hupper z hz).2.1.trans (regAssembly_sq_ofReal_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz₁ (sub_le_sub_left hεξ _)) hC.le

/-- A-L2D, conditional on intrinsic regularity and the regularity gain estimate. -/
theorem Provider.isC1HolderOnCircle_timeConstant_of_atom_lt_half_of_inputs
    (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_exists_reg_scaleR_gt_quarter_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ β c : ℝ, (1 / 4 : ℝ) < β ∧ β < 1 / 3 ∧ 0 < c ∧
          ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → c * s ^ β ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ε : ℝ, 0 < ε ∧ IsC1HolderOnCircle μ (1 / 2 + ε) := by
  obtain ⟨β, a, hβ, hβ', ha, hgrowth⟩ :=
    h_exists_reg_scaleR_gt_quarter_of_atom_lt_half F hexp hatom P hP μ hμ
  exact regAssembly_circle_of_scale_growth μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
    (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).1 ha hβ hβ' hgrowth

end FPPLattice
