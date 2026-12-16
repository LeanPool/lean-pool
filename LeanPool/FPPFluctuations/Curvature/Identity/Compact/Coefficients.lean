/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform polynomial bounds for the coefficients of the compactness estimates. -/

public section

namespace FPPCurvature

/-- All five coefficients in the linear walk estimates grow at most quadratically in (T). -/
theorem compact_walk_coefficients {H c K B₀ : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hK : 0 < K) (hB₀ : 0 ≤ B₀) :
    ∃ J : ℝ, 0 < J ∧ ∀ T : ℝ, 1 ≤ T →
      let B := B₀ * T
      let C₀ := c / (K * H ^ (1 / 10 : ℝ))
      let D := T * H ^ (1 / 20 : ℝ)
      let M := 1 + 2 * (B + B / C₀) + (2 * D / C₀) ^ 2
      let D' := D * (1 + M) ^ (1 / 2 : ℝ)
      let A := B + 2 * D'
      let V := K * (2 : ℝ) ^ (3 / 20 : ℝ) * (A + D') / c
      let S := T * (1 + B) ^ (1 / 2 : ℝ)
      M ≤ J * T ^ 2 ∧ A ≤ J * T ^ 2 ∧ V ≤ J * T ^ 2 ∧
        S * H ^ (1 / 20 : ℝ) ≤ J * T ^ 2 ∧ S * (2 : ℝ) ^ (1 / 20 : ℝ) ≤ J * T ^ 2 := by
  let C₀ := c / (K * H ^ (1 / 10 : ℝ))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let D₀ := H ^ (1 / 20 : ℝ)
  let M₀ := 1 + 2 * (B₀ + B₀ / C₀) + (2 * D₀ / C₀) ^ 2
  let D₁ := D₀ * Real.sqrt (1 + M₀)
  let A₀ := B₀ + 2 * D₁
  let V₀ := K * (2 : ℝ) ^ (3 / 20 : ℝ) * (A₀ + D₁) / c
  let S₀ := 1 + B₀
  let J := 1 + M₀ + A₀ + V₀ + S₀ * D₀ + S₀ * (2 : ℝ) ^ (1 / 20 : ℝ)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀, D₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁, D₀]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hV₀ : 0 ≤ V₀ := by dsimp [V₀]; positivity
  have hS₀ : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have h₂ : 0 ≤ (2 : ℝ) ^ (1 / 20 : ℝ) := by positivity
  refine ⟨J, by dsimp [J]; positivity, ?_⟩
  intro T hT
  dsimp only
  let B := B₀ * T
  let D := T * D₀
  let M := 1 + 2 * (B + B / C₀) + (2 * D / C₀) ^ 2
  let D' := D * (1 + M) ^ (1 / 2 : ℝ)
  let A := B + 2 * D'
  let V := K * (2 : ℝ) ^ (3 / 20 : ℝ) * (A + D') / c
  let S := T * (1 + B) ^ (1 / 2 : ℝ)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hT₂ : T ≤ T ^ 2 := by nlinarith only [mul_nonneg hT₀ (sub_nonneg.mpr hT)]
  have hT2₁ : 1 ≤ T ^ 2 := hT.trans hT₂
  have hB : B ≤ B₀ * T ^ 2 := mul_le_mul_of_nonneg_left hT₂ hB₀
  have hM : M ≤ M₀ * T ^ 2 := by
    dsimp [M, M₀, D, B]
    have hC' : B₀ * T / C₀ ≤ B₀ / C₀ * T ^ 2 := by
      rw [show B₀ * T / C₀ = B₀ / C₀ * T by ring]
      exact mul_le_mul_of_nonneg_left hT₂ (by positivity)
    rw [show (2 * (T * D₀) / C₀) ^ 2 = (2 * D₀ / C₀) ^ 2 * T ^ 2 by ring]
    change B₀ * T ≤ B₀ * T ^ 2 at hB
    linarith only [hB, hT2₁, hC']
  have hroot : (1 + M) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 + M₀) * T := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hT₀, ← Real.sqrt_mul (by positivity : 0 ≤ 1 + M₀)]
    apply Real.sqrt_le_sqrt
    nlinarith only [hM, hT2₁]
  have hD' : D' ≤ D₁ * T ^ 2 := calc
    _ ≤ D * (Real.sqrt (1 + M₀) * T) :=
      mul_le_mul_of_nonneg_left hroot (mul_nonneg hT₀ hD₀)
    _ = _ := by dsimp [D, D₁]; ring
  have hA : A ≤ A₀ * T ^ 2 := by dsimp [A, A₀]; linarith only [hB, hD']
  have hV : V ≤ V₀ * T ^ 2 := calc
    _ ≤ K * (2 : ℝ) ^ (3 / 20 : ℝ) * (A₀ * T ^ 2 + D₁ * T ^ 2) / c := by dsimp [V]; gcongr
    _ = _ := by dsimp [V₀]; ring
  have hS : S ≤ S₀ * T ^ 2 := calc
    _ ≤ T * (1 + B) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le (by dsimp [B]; linarith only [mul_nonneg hB₀ hT₀]) (by
          norm_num))
        hT₀
    _ ≤ _ := by dsimp [B, S₀]; linarith only [hT₂]
  change M ≤ J * T ^ 2 ∧ A ≤ J * T ^ 2 ∧ V ≤ J * T ^ 2 ∧
    S * D₀ ≤ J * T ^ 2 ∧ S * (2 : ℝ) ^ (1 / 20 : ℝ) ≤ J * T ^ 2
  refine ⟨hM.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)),
    hA.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)),
    hV.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)),
    (mul_le_mul_of_nonneg_right hS hD₀).trans ?_,
    (mul_le_mul_of_nonneg_right hS h₂).trans ?_⟩
  · dsimp [J]; nlinarith only [hA₀, hV₀, mul_nonneg hS₀ hD₀, mul_nonneg hS₀ h₂]
  · dsimp [J]; nlinarith only [hM₀, hV₀, mul_nonneg hS₀ hD₀, mul_nonneg hS₀ h₂]
  · dsimp [J]; nlinarith only [hM₀, hA₀, mul_nonneg hS₀ hD₀, mul_nonneg hS₀ h₂]
  · rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg T)
    dsimp [J]; nlinarith only [hM₀, hA₀, hV₀, mul_nonneg hS₀ h₂]
  · rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg T)
    dsimp [J]; nlinarith only [hM₀, hA₀, hV₀, mul_nonneg hS₀ hD₀]

end FPPCurvature
