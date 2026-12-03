/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FourFreelySeeds
public import LeanPool.Freely290.Candidate25CompactCosetSeed

/-! # Three freely seeds -/

@[expose] public section
namespace Freely290

/-- The complete branch for seed 25 supplies one of the four remaining
subform conclusions in the reduction to the original 290 statement. -/
theorem strong290_of_three_freely_seeds
    (remaining : ∀ (d : ℕ) (Q : QuadraticForm ℤ (Fin d → ℤ)), (∀ x, 0 ≤ Q x) →
      Checks Q critical → FreelySeedConclusion Q 23 ∧ FreelySeedConclusion Q 27 ∧
        FreelySeedConclusion Q 32) : Strong290 := by
  apply strong290_of_four_freely_seeds
  intro d Q hQ hc
  obtain ⟨s23,s27,s32⟩ := remaining d Q hQ hc
  exact ⟨s23,universal_of_candidate25_compact_coset hQ hc,s27,s32⟩

end Freely290
