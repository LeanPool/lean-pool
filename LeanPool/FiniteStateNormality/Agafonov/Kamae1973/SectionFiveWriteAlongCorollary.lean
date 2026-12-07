/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveComposition
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveDensityGrowth
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveIndicatorAlgebra

/-!
# The write-along form of Corollary 5

Positive lower density allows each binary sequence to be enumerated by its
strictly increasing support selector. The writing operation is then the
range indicator of the composite selector, so the selector-composition
criterion proves the equivalence.

Kamae (1973), Corollary 5, pp. 148–149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

/-- Kamae (1973), Corollary 5, pp. 148–149: if the mask and payload have
positive lower density and the mask is completely deterministic, then
writing the payload along the mask is completely deterministic exactly
when the payload is completely deterministic. -/
theorem completelyDeterministic_writeAlong_iff
    (α β : ℕ → Bool)
    (hαdensity : HasPositiveLowerDensity α)
    (hβdensity : HasPositiveLowerDensity β)
    (hαcd : IsCompletelyDeterministic α) :
    IsCompletelyDeterministic (writeAlong α β) ↔
      IsCompletelyDeterministic β := by
  have hαinf : HasInfiniteOnes α :=
    positiveLowerDensity_infiniteOnes α hαdensity
  have hβinf : HasInfiniteOnes β :=
    positiveLowerDensity_infiniteOnes β hβdensity
  have hσ : StrictMono (kthOne α) :=
    kthOne_strictMono α hαinf
  have hτ : StrictMono (kthOne β) :=
    kthOne_strictMono β hβinf
  have hgσ : HasLinearGrowth (kthOne α) :=
    positiveLowerDensity_kthOne_growth α hαdensity
  have hgτ : HasLinearGrowth (kthOne β) :=
    positiveLowerDensity_kthOne_growth β hβdensity
  have hσcd : ConditionFour (kthOne α) := by
    change IsCompletelyDeterministic (rangeIndicator (kthOne α))
    rw [rangeIndicator_kthOne α hαinf]
    exact hαcd
  have hwrite :
      rangeIndicator (kthOne α ∘ kthOne β) =
        writeAlong α β := by
    rw [rangeIndicator_comp_eq_writeAlong
      (kthOne α) (kthOne β) hσ hτ,
      rangeIndicator_kthOne α hαinf,
      rangeIndicator_kthOne β hβinf]
  have hcomp :=
    conditionFour_comp_iff
      (kthOne α) (kthOne β) hσ hτ hgσ hgτ hσcd
  simpa only [ConditionFour, hwrite,
    rangeIndicator_kthOne β hβinf] using hcomp

end Kamae1973
end Agafonov
