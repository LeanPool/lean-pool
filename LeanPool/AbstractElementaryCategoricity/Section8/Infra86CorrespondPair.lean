/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Scheme

/-!
- result: Definition 8.1 (A stationary prescription and its marked pairs)
- source: source/openai-tex/build/sections/08-marked-increments.tex:30-40
- step: where X, Y are objects of C at level µ, b ∈ Y realizes $ p_{X}, $ and Y is all-dominated
  over X + b.
- excerpt: An object of $ C^{b} $ at level µ is a triple (X, Y, b), X ≤ Y, where X, Y are objects
  of C at level µ, b ∈ Y realizes $ p_{X}, $ and Y is all-dominated over X + b.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_86_correspond_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (W' : MarkedPairScheme W P) :
    ∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.scheme.eligible,
      ∃ X' : W'.scheme.Object M.μ hμ',
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) := by
  intro M hμ'
  obtain ⟨X', a, hX, hY⟩ := W'.covers M hμ'
  exact ⟨X',
    fun v => ⟨(MarkedPairScheme.equivOfBijective (a.onX.onVertex v) (hX v)).symm.comp
      (W'.isoX X' v)⟩,
    fun v => ⟨(MarkedPairScheme.equivOfBijective (a.onY.onVertex v) (hY v)).symm.comp
      (W'.isoY X' v)⟩⟩

end
end AEC
