/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the longitudinal displacement of the anchors and their chord fluctuation. -/

public section

namespace FPPCurvature

/-- Uniform error coefficient after absorbing the energy of transverse cells of size above one. -/
theorem profileCost_absorb_near {A C ε k c : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hε : 0 < ε) (hk : 0 < k) (hc : 0 < c) (hAk : A ≤ ε / 2 * k) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ {q E K B v : ℝ}, 0 < q → 0 ≤ K → 1 ≤ B → 1 ≤ v →
      (B = 1 → E = q) → (1 < B → k * E ≤ K ∧ c * B * q ≤ E) →
      A * E + C * v ^ 2 * Real.sqrt B * q ≤ ε * K + B' * v ^ 4 * q := by
  let d := ε / 2 * k * c
  have hd : 0 < d := by dsimp [d]; positivity
  let B' := A + C + C ^ 2 / (4 * d)
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨B', hB', ?_⟩
  intro q E K B v hq hK hB hv he hg
  have hv₄ : 1 ≤ v ^ 4 := one_le_pow₀ hv
  rcases hB.eq_or_lt with h | h
  · subst B
    rw [he rfl, Real.sqrt_one, mul_one]
    have hv₂ : v ^ 2 ≤ v ^ 4 := pow_le_pow_right₀ hv (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv₂ hC.le) hq.le
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv₄ hA) hq.le
    have h₃ : 0 ≤ C ^ 2 / (4 * d) * v ^ 4 * q := by positivity
    have h₄ := mul_nonneg hε.le hK
    dsimp [B']
    nlinarith only [h₁, h₂, h₃, h₄]
  · obtain ⟨hkE, hBE⟩ := hg h
    have hE : 0 ≤ E := (mul_nonneg (mul_nonneg hc.le (zero_le_one.trans hB)) hq.le).trans hBE
    have hfirst : A * E ≤ ε / 2 * K :=
      (mul_le_mul_of_nonneg_right hAk hE).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hkE (by positivity))
    have hbudget := mul_le_mul_of_nonneg_right
      (profileCost_sqrt_budget (A := C) (v := v) hd (zero_le_one.trans hB)) hq.le
    have hpay : d * B * q ≤ ε / 2 * K := calc
      _ = ε / 2 * k * (c * B * q) := by dsimp [d]; ring
      _ ≤ ε / 2 * k * E := mul_le_mul_of_nonneg_left hBE (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkE (by positivity)
    have hextra : 0 ≤ (A + C) * v ^ 4 * q := by positivity
    dsimp [B']
    nlinarith only [hfirst, hbudget, hpay, hextra]

end FPPCurvature
