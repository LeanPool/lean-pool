/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale separation for the geometry and slack of the child projection. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Filter
open scoped Topology

/-- Uniform choices of scale separation for the small interval, motion at its ends, and
the cost and width budgets. -/
theorem project_choose_scale_gap (T₀ : ℕ) (c τ α Creg CD D σ Csl : ℝ)
    (hc : 0 < c) (hτ : 0 < τ) (hα : 0 < α) (hCreg : 0 < Creg) (hCD : 0 < CD)
    (hD : 3 ≤ D) (hσ : 0 < σ) (hCsl : 0 < Csl) :
    ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∀ (ρ ρ' : ℕ), 1 ≤ ρ' → Bstar * ρ' ≤ ρ →
      (4 * ((T₀ : ℝ) + 2) + 1) * ρ' ≤ ρ ∧
      2 * ((T₀ : ℝ) + 2) * ρ' ≤ τ * ρ / 5 ∧
      (2 * ((T₀ : ℝ) + 2) * ρ' + 1) / ρ ≤ 1 ∧
      Creg * ((2 * ((T₀ : ℝ) + 2) * ρ' + 1) / ρ) ^ α ≤ τ / 4 ∧
      ∀ Q Q' : ℝ, 0 ≤ Q' → c * ((ρ : ℝ) / ρ') ^ (1 / 10 : ℝ) * Q' ≤ Q →
        Csl * Q' ≤ σ * Q ∧ Q' ≤ Q ∧
        D * Q' ^ 2 + (Q ^ 2 + Q' ^ 2) ≤ D * Q ^ 2 ∧
        CD * Q' ^ 2 + (Q ^ 2 + Q' ^ 2) ≤ (D - 1) * Q ^ 2 := by
  let T : ℝ := T₀ + 2
  let δ := min 1 ((τ / (4 * Creg)) ^ α⁻¹)
  have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  let ε := min 1 (min (σ / Csl) (1 / (D + CD + 1)))
  have hDpos : 0 < D := by linarith only [hD]
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (ε * c)⁻¹)
  let Bstar := max (max 1 K) (max (4 * T + 1) (max (10 * T / τ) ((2 * T + 1) / δ)))
  have hBstar : 1 ≤ Bstar := (le_max_left 1 K).trans (le_max_left ..)
  refine ⟨Bstar, hBstar, fun ρ ρ' hρ' hb => ?_⟩
  have hρ'₁ : (1 : ℝ) ≤ ρ' := by exact_mod_cast hρ'
  have hρ'pos := zero_lt_one.trans_le hρ'₁
  have hρpos : (0 : ℝ) < ρ := (mul_pos (zero_lt_one.trans_le hBstar) hρ'pos).trans_le hb
  have hm₀ := mul_le_mul_of_nonneg_right (show 4 * T + 1 ≤ Bstar from
    (le_max_left ..).trans (le_max_right ..)) hρ'pos.le |>.trans hb
  have hm₁ := mul_le_mul_of_nonneg_right (show 10 * T / τ ≤ Bstar from
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) hρ'pos.le |>.trans hb
  have hδB := mul_le_mul_of_nonneg_right (show (2 * T + 1) / δ ≤ Bstar from
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))) hρ'pos.le |>.trans hb
  have hgap : 2 * T * ρ' ≤ τ * ρ / 5 := by
    have hh := (div_le_iff₀ hτ).mp (show (10 * T * ρ') / τ ≤ ρ by rwa [div_mul_eq_mul_div] at hm₁)
    nlinarith only [hh]
  have hmot : (2 * T * ρ' + 1) / ρ ≤ δ := by
    have hh := (div_le_iff₀ hδ).mp
      (show ((2 * T + 1) * ρ') / δ ≤ ρ by rwa [div_mul_eq_mul_div] at hδB)
    apply (div_le_iff₀ hρpos).mpr
    nlinarith only [hh, hρ'₁]
  have hmot' : Creg * ((2 * T * ρ' + 1) / ρ) ^ α ≤ τ / 4 := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 * T * ρ' + 1) / ρ)
      (hmot.trans (min_le_right 1 _)) hα.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ τ / (4 * Creg)), inv_mul_cancel₀ hα.ne',
      Real.rpow_one] at h
    have hh := mul_le_mul_of_nonneg_left h hCreg.le
    have he : Creg * (τ / (4 * Creg)) = τ / 4 := by field_simp
    exact hh.trans_eq he
  refine ⟨hm₀, hgap, hmot.trans (min_le_left _ _), hmot', fun Q Q' hQ' hg => ?_⟩
  have hratio : Bstar ≤ (ρ : ℝ) / ρ' := (le_div_iff₀ hρ'pos).mpr hb
  have hKg : K ≤ (ρ : ℝ) / ρ' := ((le_max_right 1 K).trans (le_max_left ..)).trans hratio
  have hcoef := (mul_le_mul_of_nonneg_right (hK _ hKg) (mul_nonneg hε.le hc.le))
  rw [inv_mul_cancel₀ (mul_pos hε hc).ne'] at hcoef
  have hQr : Q' ≤ ε * Q := by
    calc
      Q' ≤ ((((ρ : ℝ) / ρ') ^ (1 / 10 : ℝ)) * (ε * c)) * Q' :=
        le_mul_of_one_le_left hQ' hcoef
      _ = ε * (c * ((ρ : ℝ) / ρ') ^ (1 / 10 : ℝ) * Q') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hε.le
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right (hQ'.trans hQr) hε
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε ≤ σ / Csl := (min_le_right 1 _).trans (min_le_left _ _)
  have hε₃ : ε ≤ 1 / (D + CD + 1) := (min_le_right 1 _).trans (min_le_right _ _)
  have hsmall : Q' ≤ Q := hQr.trans (mul_le_of_le_one_left hQ hε₁)
  have hsl : Csl * Q' ≤ σ * Q := calc
    _ ≤ Csl * (ε * Q) := mul_le_mul_of_nonneg_left hQr hCsl.le
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm Csl ε]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hCsl).mp hε₂) hQ
  have hwidth : Q' ^ 2 ≤ ε * Q ^ 2 := calc
    _ ≤ (ε * Q) * Q := (sq Q').trans_le (mul_le_mul hQr hsmall hQ' (mul_nonneg hε.le hQ))
    _ = _ := by ring
  have hden := (le_div_iff₀ (by positivity : 0 < D + CD + 1)).mp hε₃
  have hA : (D + 1) * Q' ^ 2 ≤ Q ^ 2 := calc
    _ ≤ (D + 1) * (ε * Q ^ 2) := mul_le_mul_of_nonneg_left hwidth (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hden, mul_nonneg hCD.le hε.le])
  have hB : (CD + 1) * Q' ^ 2 ≤ Q ^ 2 := calc
    _ ≤ (CD + 1) * (ε * Q ^ 2) := mul_le_mul_of_nonneg_left hwidth (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      nlinarith only [hden, mul_nonneg hDpos.le hε.le]
  refine ⟨hsl, hsmall, ?_, ?_⟩
  · nlinarith only [hA, mul_nonneg (by linarith only [hD] : 0 ≤ D - 2) (sq_nonneg Q)]
  · nlinarith only [hB, mul_nonneg (by linarith only [hD] : 0 ≤ D - 3) (sq_nonneg Q)]

end FPPCurvature
