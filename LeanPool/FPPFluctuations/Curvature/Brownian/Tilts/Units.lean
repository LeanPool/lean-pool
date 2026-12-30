/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale units and the derivative margin for the response window (pl:2983–2994, 3079–3083). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem resp_unit_rpow (k : ℝ) (hk : 0 ≤ k) (m : ℕ) (b : ℝ) :
    (k ^ m) ^ b = k ^ ((m : ℝ) * b) := by
  rw [Real.rpow_mul hk, Real.rpow_natCast]

/-- Units of h:sec (h:sizes, h:beta pl:3079–3083, m:units-type bounds), conditional on the
published growth and derivative margin. -/
theorem resp_units_of_useful_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      1 ≤ respShift μ k t ∧
      (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20) t ∧
      c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
      scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^ 20) t
      ∧
      |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c := by
  obtain ⟨a, ha, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨κ, hκ, hderiv⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 1
  let c := min (a ^ 2) (κ / 2)
  let C := max (1 / a) ((1 / a) ^ 2)
  let B := max 1 (2 / κ)
  have hc : 0 < c := lt_min (sq_pos_of_pos ha) (by positivity)
  have hC : 0 < C := (one_div_pos.mpr ha).trans_le (le_max_left _ _)
  have hlim : Tendsto (fun k : ℕ => a * (k : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop ha
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and (hlim.eventually_ge_atTop B))
  refine ⟨c, C, hc, hC, k₀, ?_⟩
  intro k hk t ht
  obtain ⟨hk1, hkB⟩ := hk₀ k hk
  let b := (k : ℝ)
  let L := b ^ 19
  let n := b ^ 20
  have hb : 1 ≤ b := by
    change (1 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk1
  have hb0 := zero_lt_one.trans_le hb
  have hbL : b ≤ L := le_self_pow₀ hb (by norm_num)
  have hL : 1 ≤ L := hb.trans hbL
  have hLn : L ≤ n := pow_le_pow_right₀ hb (by norm_num)
  have hn := hL.trans hLn
  have hL0 := zero_lt_one.trans_le hL
  have hn0 := zero_lt_one.trans_le hn
  have hQL : 0 < scaleR μ L t := (FPPLattice.Provider.scaleR_spec μ hL0 t).1
  have hQn : 0 < scaleR μ n t := (FPPLattice.Provider.scaleR_spec μ hn0 t).1
  have hB (s : ℝ) (hbs : b ≤ s) :
      B ≤ a * s ^ (1 / 4 : ℝ) :=
    hkB.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0.le hbs (by norm_num)) ha.le)
  have hBL := (hB L hbL).trans (hgrowth t ht 1 L le_rfl hL).2.2
  have hBn := (hB n (hbL.trans hLn)).trans (hgrowth t ht 1 n le_rfl hn).2.2
  have hratio : n / L = b := by
    change b ^ 20 / b ^ 19 = b
    rw [show (20 : ℕ) = 19 + 1 by rfl, pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _
    hb0.ne')]
  have hdecay : n ^ (-(1 / 200 : ℝ)) = (b ^ (1 / 10 : ℝ))⁻¹ := by
    dsimp only [n]
    rw [resp_unit_rpow _ hb0.le]
    norm_num
    rw [Real.rpow_neg hb0.le]
  have hshort : scaleR μ L t ≤ (1 / a) * n ^ (-(1 / 200 : ℝ)) * scaleR μ n t := by
    have h := (hgrowth t ht L n hL hLn).1
    rw [hratio] at h
    rw [hdecay, one_div, ← mul_inv]
    exact (le_inv_mul_iff₀ (mul_pos ha (Real.rpow_pos_of_pos hb0 _))).2 (by
      simpa only [mul_comm (scaleR μ L t)] using h)
  have hdecaySq : (n ^ (-(1 / 200 : ℝ))) ^ 2 = n ^ (-(1 / 100 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le]
    norm_num
  have hrootSq : (n ^ (1 / 4 : ℝ)) ^ 2 = n ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le]
    norm_num
  have hW : a ^ 2 * n ^ (1 / 2 : ℝ) ≤ scaleW μ n t := by
    have h := pow_le_pow_left₀ (by positivity) (hgrowth t ht 1 n le_rfl hn).2.2 2
    simpa only [mul_pow, hrootSq, scaleW] using h
  have hWL : 0 ≤ scaleW μ L t := sq_nonneg _
  have hshift : (respShift μ k t : ℝ) ≤ scaleW μ L t := Nat.floor_le hWL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (Nat.le_floor_iff hWL).2
    have h1 := (le_max_left (1 : ℝ) (2 / κ)).trans hBL
    simpa only [Nat.cast_one, scaleW, one_pow] using pow_le_pow_left₀ zero_le_one h1 2
  · calc
      _ ≤ scaleW μ L t := hshift
      _ ≤ ((1 / a) ^ 2) * n ^ (-(1 / 100 : ℝ)) * scaleW μ n t := by
        simpa only [scaleW, mul_pow, hdecaySq] using
          pow_le_pow_left₀ hQL.le hshort 2
      _ ≤ C * n ^ (-(1 / 100 : ℝ)) * scaleW μ n t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hW
  · refine hshort.trans ?_
    gcongr
    exact le_max_left _ _
  · have hrec : 1 / scaleR μ n t ≤ κ / 2 := by
      have h := (le_max_right (1 : ℝ) (2 / κ)).trans hBn
      rw [div_le_iff₀ hκ] at h
      apply (div_le_iff₀ hQn).2
      nlinarith only [h]
    have hcκ : c ≤ κ / 2 := min_le_right _ _
    linarith only [hrec, hcκ, hderiv t ht]

end FPPCurvature
