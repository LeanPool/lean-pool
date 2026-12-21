/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Hole tip `infra_10_2_product`

Definition 10.3: finite products of copies of `p₀`, with the singleton and empty clauses.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Products of copies of the minimal type. A singleton product is exactly realization of `p₀`,
and the empty list is a product. -/
theorem infra_10_2_product (K : AbstractElementaryClass.{u}) {M0 : Model K.τ}
    (realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop) :
    ∃ productCopies : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier →
        List M.carrier → Prop,
      (∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier) (a : M.carrier),
        productCopies M f [a] ↔ realizes M f a) ∧
      (∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier),
        productCopies M f []) := by
  refine ⟨fun M f l => l = [] ∨ ∃ a, l = [a] ∧ realizes M f a, ?_, ?_⟩
  · intro M f a
    constructor
    · rintro (h | ⟨b, hb, hr⟩)
      · cases h
      · cases hb
        exact hr
    · intro h
      exact Or.inr ⟨a, rfl, h⟩
  · intro _ _
    exact Or.inl rfl

end
end AEC
