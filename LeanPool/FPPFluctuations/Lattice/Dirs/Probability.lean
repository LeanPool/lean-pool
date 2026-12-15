/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! A logarithmic cutoff makes the dyadic union bound decay faster than any power. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

theorem dirs_measure_not_regAbove_le (P : Measure (Config 1)) (μ : PtNorm 1) (v : ℝ≥0)
    (θ aS C c₁ Cs c c₂ R₀ : ℝ) (hC : 0 < C) (hc : 0 < c) (hc₂ : 0 < c₂)
    (htest : ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (R : ℝ), R₀ ≤ R →
      P {ω | ¬ LocGood μ v θ aS C c₁ Cs N p R ω} ≤
        ENNReal.ofReal (C * Real.exp (-(c * R ^ c₂)))) :
    ∀ q : ℝ, 0 < q → ∀ᶠ n : ℕ in atTop, ∀ (N : ℤ), 2 ≤ N → ∀ p : Vertex 1,
      P {ω | ¬ RegAbove μ v θ aS C c₁ Cs N p (Real.log n ^ (2 / c₂)) ω} ≤
        ENNReal.ofReal (2 * C * (n : ℝ) ^ (-q)) := by
  intro q hq
  have hc' : 0 < c₂ / 2 := by positivity
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_rpow_atTop (show 0 < 2 / c₂ by positivity)).comp hl
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hc').eventually_ge_atTop (4 / (c * c₂)))
  filter_upwards [hlim.eventually_ge_atTop (max T R₀),
    hl.eventually_ge_atTop (max 1 (2 * q / c)), eventually_ge_atTop (2 : ℕ)] with n hbase hnlog hn
      N hN p
  change max 1 (2 * q / c) ≤ Real.log n at hnlog
  let l := Real.log n ^ (2 / c₂)
  let bad (k : ℕ) := {ω : Config 1 | l ≤ (2 : ℝ) ^ k ∧
    ¬ LocGood μ v θ aS C c₁ Cs N p ((2 : ℝ) ^ k) ω}
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnlog₀ : 0 ≤ Real.log n := by linarith only [hnlog, le_max_left (1 : ℝ) (2 * q / c)]
  have heq : {ω | ¬ RegAbove μ v θ aS C c₁ Cs N p l ω} = ⋃ k, bad k := by
    ext ω
    simp only [mem_ofPred_eq, RegAbove, not_forall, exists_prop, mem_iUnion, bad]
  have hle (k : ℕ) : P (bad k) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-q)) * (2⁻¹ : ℝ≥0∞) ^ k := by
    by_cases hk : l ≤ (2 : ℝ) ^ k
    · let R := (2 : ℝ) ^ k
      have hR : 0 < R := by positivity
      have hR₀ : R₀ ≤ R := (le_max_right _ _).trans (hbase.trans hk)
      have hlogR : Real.log R ≤ (c / 2) * R ^ c₂ := by
        have h := Real.log_le_rpow_div hR.le hc'
        have hh := hT R ((le_max_left _ _).trans (hbase.trans hk))
        have hh' : 1 ≤ (c / 2) * (c₂ / 2) * R ^ (c₂ / 2) := by
          have he : 0 < (c * c₂) / 4 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hh he.le
          rw [show (c * c₂) / 4 * (4 / (c * c₂)) = 1 by field_simp] at hmul
          linarith only [hmul]
        refine h.trans ((div_le_iff₀ hc').mpr ?_)
        rw [show R ^ c₂ = R ^ (c₂ / 2) * R ^ (c₂ / 2) by
          rw [← Real.rpow_add hR, show c₂ / 2 + c₂ / 2 = c₂ by ring]]
        nlinarith only [mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hR.le (c₂ / 2))]
      have hqlog : q * Real.log n ≤ (c / 2) * R ^ c₂ := by
        have h := Real.rpow_le_rpow (by positivity : 0 ≤ l) hk hc₂.le
        have he : l ^ c₂ = Real.log n ^ (2 : ℕ) := by
          dsimp [l]
          rw [← Real.rpow_mul hnlog₀, div_mul_cancel₀ _ hc₂.ne', Real.rpow_two]
        rw [he] at h
        have hq' := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hnlog)
        nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ c / 2 by positivity),
          mul_le_mul_of_nonneg_right hq' hnlog₀]
      have hpow : Real.exp (-(c * R ^ c₂)) ≤ (n : ℝ) ^ (-q) * (2⁻¹ : ℝ) ^ k := by
        have h := Real.exp_le_exp.mpr (show -(c * R ^ c₂) ≤ -q * Real.log n - Real.log R by
          linarith)
        rw [Real.exp_sub, mul_comm (-q), ← Real.rpow_def_of_pos hn₀, Real.exp_log hR,
          div_eq_mul_inv] at h
        simpa only [R, inv_pow] using h
      have hcst := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hC.le)
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ C * (n : ℝ) ^ (-q)),
        ENNReal.ofReal_pow (by norm_num : 0 ≤ (2⁻¹ : ℝ))] at hcst
      have htwo : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [show (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal,
          ENNReal.coe_inv (by norm_num)]
        norm_num
      rw [htwo] at hcst
      refine (measure_mono ?_).trans ((htest N hN p R hR₀).trans hcst)
      intro ω hω
      exact hω.2
    · simp [bad, hk]
  rw [show Real.log n ^ (2 / c₂) = l from rfl, heq]
  calc
    _ ≤ ∑' k, P (bad k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * (n : ℝ) ^ (-q)) * (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum hle
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          mul_assoc]

end FPPLattice
