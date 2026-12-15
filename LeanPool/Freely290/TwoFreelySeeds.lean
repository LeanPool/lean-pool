/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeFreelySeeds
public import LeanPool.Freely290.Candidate23CompactCosetSeed

/-! # Two freely seeds -/

@[expose] public section
namespace Freely290

/-- After the complete seed 23 classification, the two remaining ternary
subform conclusions imply the original 290 theorem. -/
theorem strong290_of_two_freely_seeds
    (remaining : ∀ (d : ℕ) (Q : QuadraticForm ℤ (Fin d → ℤ)), (∀ x, 0 ≤ Q x) →
      Checks Q critical → FreelySeedConclusion Q 27 ∧ FreelySeedConclusion Q 32) : Strong290 := by
  apply strong290_of_three_freely_seeds
  intro d Q hQ hc
  exact ⟨universal_of_candidate23_compact_coset hQ hc, remaining d Q hQ hc⟩

end Freely290
