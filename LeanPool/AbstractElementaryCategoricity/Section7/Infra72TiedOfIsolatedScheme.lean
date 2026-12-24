/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfMarginalEmpty
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedSchemePos

/-!
Same-level Lemma 7.2 for an arbitrary working scheme. A tuple isolated relative to its
marginal, whose marginal is a tied-free extension, is itself a tied-free extension.
An empty complementary index is the marginal. A nonempty one holds on the testing tail.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72_tied_of_isolated_scheme {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν = μ → ν ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = ν →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  obtain ⟨T, hE, hpos⟩ := infra_72_tied_of_isolated_scheme_pos W hW R hR
  refine ⟨T, hE, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hlev hmem hidx hq hB hIso hExt hMarg
  by_cases hEmpty : IsEmpty cIdx
  · have : IsEmpty cIdx := hEmpty
    exact infra_72_tiedFree_of_marginal_empty W f eB e hMarg
  · exact hpos A B f hf q qB eB e hlev hmem hidx hq hB (not_isEmpty_iff.mp hEmpty)
      hIso hExt hMarg

end
end AEC
