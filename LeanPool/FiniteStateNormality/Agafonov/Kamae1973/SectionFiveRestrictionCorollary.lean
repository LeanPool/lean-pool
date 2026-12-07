/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveSelection

/-!
# Complete determinism of restrictions

If a binary sequence and a restriction mask are completely deterministic,
and both the mask and the restricted sequence have positive lower density,
then the restricted sequence is completely deterministic. This is
Kamae (1973), Section 5, Corollary 6, pp. 148–149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

/-- Restriction to a positive-lower-density completely deterministic mask
preserves complete determinism when the restricted sequence also has
positive lower density. The proof enumerates the support of the mask and
applies the selection theorem. Kamae (1973), Section 5, Corollary 6,
pp. 148–149. -/
theorem completelyDeterministic_restrictAlong
    (α β : ℕ → Bool)
    (hβdensity : HasPositiveLowerDensity β)
    (hrestrictDensity : HasPositiveLowerDensity (restrictAlong α β))
    (hαcd : IsCompletelyDeterministic α)
    (hβcd : IsCompletelyDeterministic β) :
    IsCompletelyDeterministic (restrictAlong α β) := by
  have hβinfinite : HasInfiniteOnes β :=
    positiveLowerDensity_infiniteOnes β hβdensity
  let τ : ℕ → ℕ := kthOne β
  have hτ : StrictMono τ := by
    exact kthOne_strictMono β hβinfinite
  have hmaskIdentity : rangeIndicator τ = β := by
    exact rangeIndicator_kthOne β hβinfinite
  have hmaskDensity : HasPositiveLowerDensity (rangeIndicator τ) := by
    rw [hmaskIdentity]
    exact hβdensity
  have hτcd : ConditionFour τ := by
    change IsCompletelyDeterministic (rangeIndicator τ)
    rw [hmaskIdentity]
    exact hβcd
  have hselectedDensity :
      HasPositiveLowerDensity (α ∘ τ) := by
    change HasPositiveLowerDensity (fun k => α (kthOne β k))
    exact hrestrictDensity
  change IsCompletelyDeterministic (α ∘ τ)
  exact completelyDeterministic_selection
    α τ hτ hmaskDensity hselectedDensity hαcd hτcd

end Kamae1973
end Agafonov
