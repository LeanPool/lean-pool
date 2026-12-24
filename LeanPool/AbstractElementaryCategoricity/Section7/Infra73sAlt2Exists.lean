/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sAlt2OfBlock
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sBlockRestrict

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: exhaustiveness: without a fragment of size at most h(σ) the second alternative holds
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- proof: aec.tex 2866-2878 (block restriction): "Present A = F(I) on a well-order of the level
  cardinality µ. We may choose I to have more than σ disjoint consecutive blocks ... Let J_0 consist
  of the supports of the approximation lists, together with an initial segment of order type χ^+ in
  every candidate block ... If Z_0 isolates q, we have the first alternative. Suppose it does not.
  ... Set A_* = F(J_0 ∪ J) ≤ A ... The restrictions of q^0 and q^1 to A_* are equal ... Transport
  the inclusion A_* ≤ A along f ... This is the second alternative."
- note: piece of `general_proposition_7_3`; single-model source `infra_73_block_restriction`
  (BlockRestriction.lean) and `infra_73_alt2_tied` (AltTwoTied.lean). Assembled (Dec 8) from
  `infra_73s_block_restrict` (2866-2876, the fragment Z_0 and the block arrow) and
  `infra_73s_alt2_of_block` (2878, the second alternative); the competitor q^1 ("Choose q^1 ≠ q^0 =
  q with
  the same marginal p and the same diagram on Z_0") is the failure of `IsIsolatingFragment`. The
  bound `c`
  of `infra_73s_alt2_of_block` is fed to `infra_73s_block_restrict` ("Choose an infinite χ large
  enough for
  the testing theorem at arity σ"). Route: port of the single-model files to the General
  presentation
  API (no any-scheme block presentation existed). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, exhaustiveness (any scheme).** -/
theorem infra_73s_alt2_exists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ¬ (∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ IsIsolatingFragment q e Z) →
        (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : TupleOver K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  obtain ⟨c, T4, h4, H4⟩ := infra_73s_alt2_of_block W hW T5 hT5
  obtain ⟨h, T6, h6, H6⟩ := infra_73s_block_restrict W hW T5 hT5 c
  refine ⟨h, T4 ∩ T6, h4.inter h6, ?_⟩
  rintro μ ⟨m4, m6⟩ hμ A q uIdx cIdx e hq hidx hnot
  obtain ⟨seq, hc, hτμ, hlong, ι, Z, hι, hιμ, hZ⟩ := H6 μ m6 hμ q e hq hidx
  have hnF : ¬ IsIsolatingFragment q e Z := fun hF => hnot ⟨ι, Z, hι, hF⟩
  have hforall : ¬ ∀ (q' : TupleOver K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx),
      q'.ν = μ →
      SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
      W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
      SameGaloisType q q' e e' := fun hall => hnF ⟨hιμ, hall⟩
  obtain ⟨q', hq'⟩ := not_forall.mp hforall
  obtain ⟨e', he'⟩ := not_forall.mp hq'
  obtain ⟨hq'ν, he'⟩ := not_imp.mp he'
  obtain ⟨hm, he'⟩ := not_imp.mp he'
  obtain ⟨hde, hneq⟩ := not_imp.mp he'
  obtain ⟨g, hg, hfix, hres⟩ := hZ q' e' hq'ν hm hde
  exact H4 μ m4 hμ q e hq hidx seq hc hτμ hlong q' e' hq'ν hm hneq g hg hfix hres

end
end AEC
