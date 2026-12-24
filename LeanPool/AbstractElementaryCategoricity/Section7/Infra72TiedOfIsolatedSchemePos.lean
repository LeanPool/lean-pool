/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedStepAtLevel

/-!
Same-level Lemma 7.2 when the complementary coordinates are nonempty. The move isomorphism
is built on the testing tail, and the marginal Galois type along that arrow is
`infra_72_marginal_galois`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72_tied_of_isolated_scheme_pos {K : AbstractElementaryClass.{u}}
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
        #q.idx < ν → q.ν = ν → qB.ν = ν → Nonempty cIdx →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW R hR
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hlev hmem hidx hq hB _hne hIso hExt hTied
  subst hlev
  have hμν : hμ = hν := proof_irrel hμ hν
  subst hμν
  intro seq ι Z Z0 hlong hιτ hιμ hmove
  obtain ⟨wι, Wfrag, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hIso
  exact infra_72_tied_step_at_level W hW tail hmem f hf q qB eB e Wfrag hfrag hExt
    hq hB hidx seq Z Z0 hmove hlong hιτ hιμ hTied

end
end AEC
