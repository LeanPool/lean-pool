/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence
public import LeanPool.FiniteStateNormality.Agafonov.SupportBoundaryExample

/-!
# Support Boundary Divergence
-/

@[expose] public section

namespace Agafonov.SupportBoundaryExample
open Filter Topology
open scoped ENNReal

/-- Every positive block length has infinite KL at every positive block prefix. -/
theorem all_block_KL_top (k : ℕ) (hk : 0 < k) (n : ℕ) :
    blockKL oneThenZero zeroLaw k n = ∞ := by
  apply blockKL_top_of_initial_zero _ _ _ k hk n
  simp [zeroLaw, oneThenZero]

theorem all_lower_block_divergence_top (k : ℕ) (hk : 0 < k) :
    lowerBlockDivergence oneThenZero zeroLaw k = ∞ := by
  apply lowerBlockDivergence_top_of_initial_zero
  · simp [zeroLaw, oneThenZero]
  · exact hk

theorem all_upper_block_divergence_top (k : ℕ) (hk : 0 < k) :
    upperBlockDivergence oneThenZero zeroLaw k = ∞ := by
  apply upperBlockDivergence_top_of_initial_zero
  · simp [zeroLaw, oneThenZero]
  · exact hk

/-- Full literal divergence endpoint for the explicit E01 counterexample. -/
theorem E01_normal_with_infinite_divergence :
    IsWeightedNormal zeroLaw oneThenZero ∧
      lowerDivergence oneThenZero zeroLaw = ∞ ∧
      upperDivergence oneThenZero zeroLaw = ∞ := by
  refine ⟨oneThenZero_normal, ?_, ?_⟩
  · apply lowerDivergence_top_of_initial_zero
    simp [zeroLaw, oneThenZero]
  · apply upperDivergence_top_of_initial_zero
    simp [zeroLaw, oneThenZero]

theorem E01_arbitrary_support_characterization_false :
    ¬ (∀ (α : LetterDistribution 2) (x : ℕ → Fin 2),
      IsWeightedNormal α x ↔ upperDivergence x α = 0) := by
  intro h
  have he := (h zeroLaw oneThenZero).mp oneThenZero_normal
  rw [E01_normal_with_infinite_divergence.2.2] at he
  exact ENNReal.top_ne_zero he

end Agafonov.SupportBoundaryExample
