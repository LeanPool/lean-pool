/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.TwoFreelySeeds
public import LeanPool.Freely290.Candidate27EmbeddedSeed
public import LeanPool.Freely290.Candidate32FreelySeed

/-! # Strong 290 of candidate 32 -/

@[expose] public section
namespace Freely290

/-- Universality follows from the 34 ternary escalation branches. -/
theorem strong290_of_freely_seeds : Strong290 := by
  apply strong290_of_two_freely_seeds
  intro d Q hQ hc
  exact ⟨universal_of_candidate27_embedded_seed hQ hc, universal_of_candidate32_freely hQ hc⟩

/-- The original conditional formulation is a corollary of the unconditional seed proof. -/
theorem strong290_of_candidate32_orbits
    (_ : ∀ d : ℕ, ∀ Q : QuadraticForm ℤ (Fin d → ℤ), Q.PosDef → Checks Q critical →
      Candidate32TargetConclusion Q 333)
    (_ : ∀ d : ℕ, ∀ Q : QuadraticForm ℤ (Fin d → ℤ), Q.PosDef → Checks Q critical →
      Candidate32TargetConclusion Q 462) : Strong290 := strong290_of_freely_seeds

end Freely290
