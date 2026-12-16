/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choosing the logarithmic power and absorbing the number of cells in their tail bound. -/

public section

namespace FPPCurvature

open Filter
open scoped Topology

/-- A fixed power of the logarithm dominates the cost and transverse range budgets. -/
theorem old_eventually_channel_budgets {C A B c C₁ C₂ Ca M : ℝ}
    (hA : max C 2 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCa : 0 ≤ Ca) (hM : 0 ≤ M) :
    ∀ᶠ K : ℝ in atTop, let U := (C₁ + C₂ * Real.log K ^ C) * M + 2
      let E := Ca * (Real.log K ^ (2 : ℝ) + 1)
      1 ≤ K ∧ 1 ≤ Real.log K ∧ max U E ≤ Real.log K ^ A ∧
        B + (U + 2 * E) / c ≤ Real.log K ^ A := by
  let a := max C 2
  let L := (C₁ + C₂) * M + 2
  let V := 2 * Ca
  let R := L + V + B + (L + 2 * V) / c
  have ha : 0 ≤ a := (show (0 : ℝ) ≤ 2 by norm_num).trans (le_max_right ..)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ends_eventually_mul_log_rpow_le (A := a) (B := A) (C := R) hA] with K hK hz hR'
  intro U E
  have ha₁ := Real.one_le_rpow hz ha
  have hU : U ≤ L * Real.log K ^ a := by
    have hc' := Real.rpow_le_rpow_of_exponent_le hz (le_max_left C 2)
    have h₁ := mul_le_mul_of_nonneg_right
      (add_le_add (le_mul_of_one_le_right hC₁ ha₁) (mul_le_mul_of_nonneg_left hc' hC₂)) hM
    have h₂ := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 by norm_num) ha₁
    dsimp only [U, L]
    linarith only [h₁, h₂]
  have hE : E ≤ V * Real.log K ^ a := by
    have h := Real.rpow_le_rpow_of_exponent_le hz (le_max_right C 2)
    have h' := mul_le_mul_of_nonneg_left (add_le_add h ha₁) hCa
    dsimp only [E, V]
    linarith only [h']
  have hfrac : 0 ≤ (L + 2 * V) / c := div_nonneg (by positivity) hc.le
  have hRU : L ≤ R := by dsimp [R]; linarith only [hB, hV, hfrac]
  have hRE : V ≤ R := by dsimp [R]; linarith only [hB, hL, hfrac]
  refine ⟨hK, hz, max_le (hU.trans ((mul_le_mul_of_nonneg_right hRU (by positivity)).trans hR'))
    (hE.trans ((mul_le_mul_of_nonneg_right hRE (by positivity)).trans hR')), ?_⟩
  have hadd : U + 2 * E ≤ (L + 2 * V) * Real.log K ^ a := by
    linarith only [hU, mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ B * Real.log K ^ a + ((L + 2 * V) * Real.log K ^ a) / c :=
      add_le_add (le_mul_of_one_le_right hB ha₁) (div_le_div_of_nonneg_right hadd hc.le)
    _ = (B + (L + 2 * V) / c) * Real.log K ^ a := by ring
    _ ≤ R * Real.log K ^ a := mul_le_mul_of_nonneg_right (by dsimp [R]; linarith only [hL, hV])
      (by positivity)
    _ ≤ _ := hR'

/-- The probability budget for polynomially many d:amp cells. -/
theorem old_eventually_cell_tail {Ca c V η : ℝ} (hCa : 0 < Ca) (hc : 0 < c)
    (hV : 0 < V) (hη : 0 < η) :
    ∀ᶠ K : ℝ in atTop,
      (4 * V * K ^ (3 : ℕ)) * (Ca * Real.exp (-(c * Real.log K ^ (2 : ℝ)))) ≤ η := by
  filter_upwards [ends_eventually_stretchedExp_log_le_rpow (κ := 1) (D := 4) hc (by norm_num),
    eventually_ge_atTop (max 1 (4 * V * Ca / η))] with K he hK
  have hK₁ := (le_max_left _ _).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have he' : Real.exp (-(c * Real.log K ^ (2 : ℝ))) ≤ K ^ (-4 : ℝ) := by simpa using he
  calc
    _ ≤ (4 * V * K ^ (3 : ℕ)) * (Ca * K ^ (-4 : ℝ)) := by gcongr
    _ = 4 * V * Ca / K := by
      rw [Real.rpow_neg hK₀.le]
      norm_num only [Real.rpow_ofNat]
      field_simp
    _ ≤ η := by
      apply (div_le_iff₀ hK₀).mpr
      rw [mul_comm η]
      exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans hK)

/-- The single translated channel interval has a small probability of exceeding the log level. -/
theorem old_eventually_interval_tail {C c κ η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ K : ℝ in atTop, C * Real.exp (-c * Real.log K ^ κ) ≤ η := by
  have ht := ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).const_mul_atTop hc
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hη)] with K hK
  simpa only [Function.comp_apply, neg_mul] using hK.le

end FPPCurvature
