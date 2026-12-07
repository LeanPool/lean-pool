/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CollectiveImpliesCD
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Preservation
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Surjectivity
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ConditionChain

/-!
# Kamae (1973), Theorem 4 (finite alphabet)

T. Kamae, *Subsequences of normal sequences*, Israel J. Math. 16 (1973), Theorem 4, p. 147.
For a non-Dirac letter law `P` and a strictly increasing selector `τ` of linear growth, the
four conditions are equivalent:

1. every `P`-normal sequence is a `τ`-collective (`ConditionOne`);
2. selection along `τ` preserves `P`-normality (`ConditionTwo`);
3. the image of the `P`-normal sequences under selection is exactly the set of `P`-normal
   sequences (`ConditionThree`);
4. the range indicator of `τ` is completely deterministic (`ConditionFour`).

The nontrivial directions are `1 ⇒ 4` (`collectiveImpliesCD`, Theorem 3), `4 ⇒ 2`
(`preservation`, Lemma 4.1) and `4 ⇒ 3` (`surjectivity`, statement (4.9)). The remaining
implications `3 ⇒ 2 ⇒ 1` are immediate from the definitions (`ConditionChain`).
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- Kamae (1973), Theorem 4, finite-alphabet form: for a non-Dirac `P` and a strictly
increasing `τ` of linear growth, Conditions 1, 2 and 3 are each equivalent to Condition 4. -/
theorem theorem4 : Theorem4Statement := by
  intro b P τ hP hτ hgrowth
  have h12 : ConditionTwo P τ → ConditionOne P τ := conditionOne_of_conditionTwo
  have h32 : ConditionThree P τ → ConditionTwo P τ := conditionTwo_of_conditionThree
  have h14 : ConditionOne P τ → ConditionFour τ := collectiveImpliesCD P τ hτ hP
  have h42 : ConditionFour τ → ConditionTwo P τ := preservation P τ hτ hgrowth
  have h43 : ConditionFour τ → ConditionThree P τ := surjectivity P τ hτ hgrowth
  exact ⟨⟨h14, fun h4 => h12 (h42 h4)⟩,
    ⟨fun h2 => h14 (h12 h2), h42⟩,
    ⟨fun h3 => h14 (h12 (h32 h3)), h43⟩⟩

end Agafonov.Kamae1973
