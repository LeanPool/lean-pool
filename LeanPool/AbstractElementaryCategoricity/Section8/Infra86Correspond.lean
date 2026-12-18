/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86CorrespondObj
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86CorrespondPair
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86CorrespondArrow

/-!
On an unbounded further class of sufficiently closed eligible levels, Cᵇ is again a working scheme,
with componentwise arrows, fixed template Fᵇ, and mixed arrows between these levels.

Objects, marked pairs, and permitted arrows are separate tips.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_86_correspond {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (W' : MarkedPairScheme W P) :
    (∀ μ (hμ : μ ∈ W'.scheme.eligible) (X' : W'.scheme.Object μ hμ),
      ∃ M : MarkedPair K S W P, M.μ = μ ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.scheme.eligible,
      ∃ X' : W'.scheme.Object M.μ hμ',
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ μ ν (hμ : μ ∈ W'.scheme.eligible) (hν : ν ∈ W'.scheme.eligible)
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
          ((W.asSystem N.hμ N.Y).obj v).carrier))) := by
  exact ⟨infra_86_correspond_obj W P W', infra_86_correspond_pair W P W',
    infra_86_correspond_arrow W P W'⟩

end
end AEC
