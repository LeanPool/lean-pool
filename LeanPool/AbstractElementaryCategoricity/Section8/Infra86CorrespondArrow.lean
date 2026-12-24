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
- source: source/openai-tex/build/sections/08-marked-increments.tex:34-40
- step: An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark.
- excerpt: The inclusions and the mark are part of the structure. An arrow is a commuting pair of
  componentwise strong embeddings taking the mark to the mark. The notation X ≤ Y records an actual
  inclusion; arbitrary arrows are put into this form by replacing the codomain with an isomorphic
  copy.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_86_correspond_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (W' : MarkedPairScheme W P) :
    ∀ μ ν (hμ : μ ∈ W'.scheme.eligible) (hν : ν ∈ W'.scheme.eligible)
      (X' : W'.scheme.Object μ hμ) (Y' : W'.scheme.Object ν hν)
      (f : SystemArrow K S.doubled (W'.scheme.asSystem hμ X') (W'.scheme.asSystem hν Y')),
      W'.scheme.permitted (X := X') (Y := Y') f →
      ∃ (M N : MarkedPair K S W P) (_arr : MarkedArrow K S W P M N),
        M.μ = μ ∧ N.μ = ν ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hν Y').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hν Y').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.Y).obj v).carrier)) := by
  intro μ ν hμ hν X' Y' f hf
  obtain ⟨a, -, -⟩ := (W'.permitted_iff X' Y' f).1 hf
  exact ⟨W'.pres X', W'.pres Y', a, W'.pres_level X', W'.pres_level Y',
    fun v => ⟨W'.isoX X' v⟩, fun v => ⟨W'.isoY X' v⟩,
    fun v => ⟨W'.isoX Y' v⟩, fun v => ⟨W'.isoY Y' v⟩⟩

end
end AEC
