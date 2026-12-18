/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBExist
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBLift
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBTesting
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBRestrict

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B; it is its free lift.
- note: stated for the pointed scheme of Proposition 10.6 (aec.tex:4066), with `p₀` from `D`
  (`D.M0`, `D.realizes`): only tuples over pointed objects at its levels whose entries realize `p₀`
  over the indicated copy. It was stated for an arbitrary working package with an unrelated `p₀`,
  and claimed every nonalgebraic singleton is a free lift of it, which the paper does not claim.
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the
  permitted mixed arrows. Naming further bounded data of a fixed diagram within the base does not
  change type computation over the whole base.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_6_pB (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    -- existence of `p^B` over each pointed object
    (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
      ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
        q.ν = μ ∧ Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) ∧
    -- uniqueness of the nonalgebraic extension of `p₀` over the whole base
    (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
      (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
      Nonempty (q₁.idx ≃ PUnit.{u + 1}) → q₁.ν = μ → q₂.ν = μ →
      q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
      SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) ∧
    -- the family lifts freely along pointed arrows, including permitted mixed arrows
    (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
      (B : W.Object μ hμ) (B' : W.Object ν hν)
      (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
      (_hf : W.permitted (X := B) (Y := B') f)
      (q : TupleOver K oneVertexShape.{u} W hμ B),
      Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q.NonAlg → q.ExtendsP0 D C →
      ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
        q'.ν = ν ∧ q'.NonAlg ∧ q'.ExtendsP0 D C ∧ General.IsTiedFreeMixed f q q' e ∧
        ∃ (r : TupleOver K oneVertexShape.{u} W hμ B) (er : r.idx ≃ q'.idx),
          TupleOver.SectionRestrictOf f q' r er ∧
            SameGaloisType q r (e.trans er.symm) (Equiv.refl r.idx)) := by
  refine ⟨infra_10_6_pB_exist K D hD hD0 W hW hlev hne C hPS, ?_,
    infra_10_6_pB_lift K D hD hD0 W hW hlev hne C hPS⟩
  intro μ hμ B q₁ q₂ e hsing hν1 hν2 hn1 hn2 hx1 hx2
  -- the uniform comparison size fits below λ₀ (aec.tex 4070 "a fixed bound below λ₀")
  have hsz : (singleModelDataOfCategorical K).g aleph0 + ls K < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  exact infra_10_6_pB_testing K D hD hD0 W hW hlev hne C hPS μ hμ B q₁ q₂ e hsing hν1 hν2 hn1 hn2
    hx1 hx2
    (fun β hβ Z i => infra_10_6_pB_restrict K D hD hD0 hD0.closedLevel.ls_lt.le W hlev C μ hμ B
      q₁ q₂ e hn1 hn2 hx1
      hx2 β (hβ.trans_lt hsz) Z i)

end
end AEC
