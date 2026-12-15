/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Theorem4
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveSelectorGrowth
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveNormalityAlgebra

/-!
# Complete determinism under selector composition

Theorem 4 turns complete determinism into preservation of weighted normality.
Preservation composes in the forward direction, while the reverse direction
uses the normal-preimage half of Condition 3 to cancel the outer selector.
This is Kamae (1973), Theorem 5, pp. 148–149.
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- Kamae (1973), Theorem 5: if the outer selector is completely
deterministic, then a composite selector is completely deterministic exactly
when its inner selector is. -/
theorem conditionFour_comp_iff
    (σ τ : ℕ → ℕ)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (hgσ : HasLinearGrowth σ) (hgτ : HasLinearGrowth τ)
    (hσcd : ConditionFour σ) :
    ConditionFour (σ ∘ τ) ↔ ConditionFour τ := by
  have htwo : 0 < (2 : ℕ) := by omega
  let P : LetterDistribution 2 := LetterDistribution.uniform 2 htwo
  have hnotPointMass : ¬ IsPointMass P := by
    rintro ⟨a, ha⟩
    have hconstant : ∀ i : Fin 2, P.prob i = 1 := by
      intro i
      have hsame : P.prob i = P.prob a := by
        simp [P, LetterDistribution.uniform]
      exact hsame.trans ha
    have hsum := P.sum_eq_one
    have htwoEq : (2 : ℝ) = 1 := by
      simp [hconstant] at hsum
    linarith
  have hcompMono : StrictMono (σ ∘ τ) := hσ.comp hτ
  have hcompGrowth : HasLinearGrowth (σ ∘ τ) :=
    hasLinearGrowth_comp σ τ hσ hτ hgσ hgτ
  have hσTheory := theorem4 P σ hnotPointMass hσ hgσ
  have hτTheory := theorem4 P τ hnotPointMass hτ hgτ
  have hcompTheory :=
    theorem4 P (σ ∘ τ) hnotPointMass hcompMono hcompGrowth
  constructor
  · intro hcompcd
    have hσthree : ConditionThree P σ :=
      (hσTheory.2.2).mpr hσcd
    have hcompTwo : ConditionTwo P (σ ∘ τ) :=
      (hcompTheory.2.1).mpr hcompcd
    have hτtwo : ConditionTwo P τ :=
      conditionTwo_cancel_left hσthree hcompTwo
    exact (hτTheory.2.1).mp hτtwo
  · intro hτcd
    have hσtwo : ConditionTwo P σ :=
      (hσTheory.2.1).mpr hσcd
    have hτtwo : ConditionTwo P τ :=
      (hτTheory.2.1).mpr hτcd
    have hcompTwo : ConditionTwo P (σ ∘ τ) :=
      conditionTwo_comp hσtwo hτtwo
    exact (hcompTheory.2.1).mp hcompTwo

end Agafonov.Kamae1973
