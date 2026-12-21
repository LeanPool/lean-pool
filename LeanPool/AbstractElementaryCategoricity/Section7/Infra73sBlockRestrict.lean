/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sBrCore
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sBrFix
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRestrictType

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the block restriction: a bounded fragment Z_0 on which every competitor has the restriction
  of q
  to a block copy A_* of A, by an arrow A → A fixing a long approximation list of q
- excerpt: aec.tex 2866-2876 "Choose an infinite χ large enough for the testing theorem at arity σ,
  for the
  approximation lists for q and its marginal p, and for the finitely many joint comparisons made
  below.
  These choices are uniform in σ. ... Present A = F (I) on a well-order of the level cardinality µ.
  We may
  choose I to have more than σ disjoint consecutive blocks, each of order type and cardinality µ
  ... Let
  J_0 consist of the supports of the approximation lists, together with an initial segment of order
  type
  χ^+ in every candidate block. Its size has a bound depending only on σ. Let Z_0 be the set of all
  term
  values on J_0. ... Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0. By
  Lemma
  6.4, give both types placements over the displayed presentation of A, and amalgamate their support
  orders over I. ... We can therefore choose a candidate block J whose interior contains neither a
  hit nor
  a cut of either placement. Set A_* = F (J_0 ∪ J) ≤ A. ... The restrictions of q^0 and q^1 to A_*
  are
  equal. ... The testing theorem proves equality over A_*. ... an isomorphism f: A_* ≃ A may be
  chosen to
  fix those bounded lists, by bounded diagram homogeneity."
- note: piece of `infra_73s_alt2_exists`; assembled (Dec 8) from `infra_73s_br_core` (the block copy
  i : A_* → A, 2866-2874) and `infra_73s_br_fix` (2876 "an isomorphism f: A_* ≃ A may be chosen to
  fix
  those bounded lists"), with g = φ ≫ i; port of `infra_73_block_restriction`
  (BlockRestriction.lean)
  to the General presentation API (`TermPresentationData` / `General.NaturalPresentation`: `pres`,
  `natural`, `arrow`; Lemma 6.4 `General.general_64_wellOrdered`; homogeneity `W.diagram_iso`;
  testing
  `infra_72_differing_test`). The order combinatorics (`Infra73MeetsBlock`, `infra_73_clean_block`,
  `infra73Mv`, `infra_73_reservoir`) are order-generic and are reused. The input bound `c` is "χ
  large
  enough for the testing theorem ... and for the finitely many joint comparisons made below"
  (2866): the
  approximation list is at least `c(σ)` long. `A_* ≤ A` followed by `f : A_* ≃ A` is one arrow
  `g : A → A` fixing the list. Interpretation (uniformity in σ read as: for each bound `c` one `h`
  and
  one eligible subclass serve every σ below the level), not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, block restriction (any scheme).** -/
theorem infra_73s_block_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (c : Cardinal.{u} → Cardinal.{u}) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∃ seq : ApproximationSequence q, c (#q.idx + ℵ₀) ≤ seq.τ ∧ seq.τ < μ ∧
          seq.τ + ℵ₀ < #(seq.κIndex) ∧
        ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ #ι < μ ∧
          ∀ (q' : TupleOver K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
            SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
            W.DiagramEq (X := q.host) (Y := q'.host)
              (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
            ∃ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
              (hg : W.permitted (X := A) (Y := A) g),
              (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
              Occurrence K S (W.asSystem hμ A)) = seq.family i j) ∧
              SameGaloisType (q.restrict g hg) (q'.restrict g hg) e e' := by
  obtain ⟨h, T, hT, H⟩ := infra_73s_br_core W hW T5 hT5 c
  refine ⟨h, T, hT, ?_⟩
  intro μ hμT hμ A q uIdx cIdx e hq hidx
  obtain ⟨seq, hc, hτμ, hlong, ι, Z, hι, hιμ, hZ⟩ := H μ hμT hμ q e hq hidx
  refine ⟨seq, hc, hτμ, hlong, ι, Z, hι, hιμ, ?_⟩
  intro q' e' hq'ν hm hde
  obtain ⟨Astar, i, hi, xs, hxs, hS⟩ := hZ q' e' hq'ν hm hde
  obtain ⟨φ, hφ, hfixφ⟩ := infra_73s_br_fix i hi xs seq.concat_bounded
  refine ⟨SystemArrow.comp φ i, W.comp φ i hφ hi, ?_, infra_79s_restrict_type φ hφ hS⟩
  intro k j
  have hk := congrArg (fun o : Occurrence K S (W.asSystem hμ Astar) =>
    (⟨o.1, i.onVertex o.1 o.2⟩ : Occurrence K S (W.asSystem hμ A))) (hfixφ (k, j))
  rw [← hxs k j]
  exact hk

end
end AEC
