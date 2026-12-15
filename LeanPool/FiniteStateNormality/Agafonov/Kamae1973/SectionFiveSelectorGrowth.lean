/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear growth under selector composition

Eventual linear bounds compose after pulling the outer bound back along the
inner selector.  This is the growth calculation used in the proof of Kamae
(1973), Theorem 5.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open Filter

/-- Eventual linear growth is preserved under composition of strictly
increasing selectors.  This is closure of condition (4.10) used in Kamae
(1973), Section 5, Theorem 5. -/
theorem hasLinearGrowth_comp
    (σ τ : ℕ → ℕ)
    (_hσ : StrictMono σ) (hτ : StrictMono τ)
    (hgσ : HasLinearGrowth σ) (hgτ : HasLinearGrowth τ) :
    HasLinearGrowth (σ ∘ τ) := by
  rcases hgσ with ⟨Cσ, hCσ⟩
  rcases hgτ with ⟨Cτ, hCτ⟩
  refine ⟨max Cσ 0 * max Cτ 0, ?_⟩
  have hσAlong :
      ∀ᶠ n : ℕ in atTop,
        (σ (τ n) : ℝ) ≤ Cσ * (τ n : ℝ) := by
    exact hτ.tendsto_atTop.eventually hCσ
  refine (hσAlong.and hCτ).mono ?_
  intro n hn
  rcases hn with ⟨hσn, hτn⟩
  have hσBound :
      (σ (τ n) : ℝ) ≤ max Cσ 0 * (τ n : ℝ) := by
    exact hσn.trans
      (mul_le_mul_of_nonneg_right
        (le_max_left Cσ 0) (Nat.cast_nonneg (τ n)))
  have hτBound :
      (τ n : ℝ) ≤ max Cτ 0 * (n : ℝ) := by
    exact hτn.trans
      (mul_le_mul_of_nonneg_right
        (le_max_left Cτ 0) (Nat.cast_nonneg n))
  have hcomp :
      (σ (τ n) : ℝ) ≤
        (max Cσ 0 * max Cτ 0) * (n : ℝ) := by
    calc
      (σ (τ n) : ℝ) ≤ max Cσ 0 * (τ n : ℝ) := hσBound
      _ ≤ max Cσ 0 * (max Cτ 0 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hτBound (le_max_right Cσ 0)
      _ = (max Cσ 0 * max Cτ 0) * (n : ℝ) :=
        (mul_assoc _ _ _).symm
  simpa only [Function.comp_apply] using hcomp

end Kamae1973
end Agafonov
