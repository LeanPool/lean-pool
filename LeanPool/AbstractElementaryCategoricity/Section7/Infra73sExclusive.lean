/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: exclusivity: a relatively isolated type is not in the second alternative
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- proof: aec.tex 2880 "Lemma 7.2 excludes the second alternative when q is isolated, even if an
  initially given isolating fragment was larger." The same-level `infra_72_tied_of_isolated_scheme`.
- note: piece of `general_proposition_7_3`. "q_B ≠ q_{B^fr}" and "q_B ↾ u = tp(u/A)_{B^fr}" are read
  with tied freeness (aec.tex 2802 "We write p_{B^fr} for the free lift p^B of Theorem 6.10";
  interpretation already recorded for Section 7). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, exclusivity (any scheme).** An isolating fragment of any bounded size excludes the
second alternative. -/
theorem infra_73s_exclusive {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        (∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)), IsIsolatingFragment q e Z) →
        ¬ (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : TupleOver K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  obtain ⟨T, hT, h72⟩ := infra_72_tied_of_isolated_scheme W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  rintro μ hμT hμ A q uIdx cIdx e hq hidx ⟨ι, Z, hZ⟩ ⟨B, f, hf, qB, eB, hB, hExt, hMarg, hnot⟩
  exact hnot (h72 A B f hf q qB eB e rfl hμT hidx hq hB (IsRelativelyIsolated.of_fragment hZ)
    hExt hMarg)

end
end AEC
