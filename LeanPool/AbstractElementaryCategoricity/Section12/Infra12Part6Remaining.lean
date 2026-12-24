/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6Above

/-!
# Hole tip `infra_12_6_remaining`

The cardinals above the realization threshold are an unbounded class.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Set

theorem infra_12_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∀ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u},
      EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {B : Type u} (q0 : B → SupportTerm E.lab E.arity J), (∀ b a, (q0 b).pos a ∉ V) →
        LayoutTestingBound K E D q0 μ g →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z (fun k => q0 (q k)))
                  (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) := by
  exact infra_12_6_above K E D

end
end AEC
