/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.CocycleHorizontalNormalization

/-! # Common Correction Budget -/

@[expose] public section
namespace OAI

section

namespace Erdos3

theorem exists_common_correction_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (p + (s + 2)) ^ (s + 2) * (p + 1) + (p + 2) ^ a + p + 2
      let t := ((q + 2) ^ 10 + 2) ^ 4
      separationBudget t + (t + 2) ^ 36 + ((t + 2) ^ 18 + t) ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) * (Polynomial.X + 1) +
    (Polynomial.X + 2) ^ a + Polynomial.X + 2
  let J : Polynomial ℕ := ((P + 2) ^ 10 + 2) ^ 4
  let B : Polynomial ℕ := (J + 2) ^ 48 + (J + 2) ^ 24 + J + 1 +
    (J + 2) ^ 36 + ((J + 2) ^ 18 + J)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [B, J, P, separationBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
