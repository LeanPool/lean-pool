/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveAndClosure
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveComposition
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveDensityGrowth
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveSelectionIdentity

/-!
# Complete determinism under selection

If a selector mask and the selected sequence both have positive lower
density, and the original sequence and the mask are completely
deterministic, then the selected sequence is completely deterministic.
The proof is Kamae (1973), Theorem 6, pp. 148–149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

/-- Selection preserves complete determinism when the selector mask and
the selected sequence have positive lower density. The proof combines
Lemma 5.1, the support-enumerator form of equation (5.1), and the reverse
direction of Theorem 5. Kamae (1973), Theorem 6, pp. 148–149. -/
theorem completelyDeterministic_selection
    (α : ℕ → Bool) (τ : ℕ → ℕ)
    (hτ : StrictMono τ)
    (hmaskDensity : HasPositiveLowerDensity (rangeIndicator τ))
    (hselectedDensity : HasPositiveLowerDensity (α ∘ τ))
    (hαcd : IsCompletelyDeterministic α)
    (hτcd : ConditionFour τ) :
    IsCompletelyDeterministic (α ∘ τ) := by
  have hselectedInfinite :
      HasInfiniteOnes (α ∘ τ) :=
    positiveLowerDensity_infiniteOnes (α ∘ τ) hselectedDensity
  have hselectorGrowth : HasLinearGrowth τ :=
    positiveLowerDensity_rangeIndicator_growth τ hτ hmaskDensity
  have hselectedEnumeratorGrowth :
      HasLinearGrowth (kthOne (α ∘ τ)) :=
    positiveLowerDensity_kthOne_growth (α ∘ τ) hselectedDensity
  have hselectedEnumeratorMono :
      StrictMono (kthOne (α ∘ τ)) :=
    kthOne_strictMono (α ∘ τ) hselectedInfinite
  have hmaskCD : IsCompletelyDeterministic (rangeIndicator τ) := by
    exact hτcd
  have handCD :
      IsCompletelyDeterministic
        (pointwiseAnd α (rangeIndicator τ)) :=
    completelyDeterministic_pointwiseAnd
      α (rangeIndicator τ) hαcd hmaskCD
  have hcompositeIndicator :
      rangeIndicator (τ ∘ kthOne (α ∘ τ)) =
        pointwiseAnd α (rangeIndicator τ) :=
    rangeIndicator_comp_kthOne_eq_pointwiseAnd
      α τ hτ hselectedInfinite
  have hcompositeCD :
      ConditionFour (τ ∘ kthOne (α ∘ τ)) := by
    change IsCompletelyDeterministic
      (rangeIndicator (τ ∘ kthOne (α ∘ τ)))
    rw [hcompositeIndicator]
    exact handCD
  have henumeratorCD :
      ConditionFour (kthOne (α ∘ τ)) :=
    (conditionFour_comp_iff
      τ (kthOne (α ∘ τ))
      hτ hselectedEnumeratorMono
      hselectorGrowth hselectedEnumeratorGrowth hτcd).mp
      hcompositeCD
  rw [← rangeIndicator_kthOne (α ∘ τ) hselectedInfinite]
  exact henumeratorCD

end Kamae1973
end Agafonov
