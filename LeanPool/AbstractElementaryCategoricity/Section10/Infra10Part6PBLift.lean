/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBExist
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBLiftSection
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBLiftTied

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: Uniqueness and transitivity of free extension prove the assertion for pointed arrows.
- note: lifting clause of Proposition 10.6 (aec.tex 4066, 4070): p^B lifts freely along pointed
  arrows, including the permitted mixed arrows; tied free lift (General.IsTiedFreeMixed)
  restricting to p^B in a section at B's level (aec.tex 2802).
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

/-- **Proposition 10.6, lifting clause** (aec.tex 4066 "This family lifts freely along pointed
  arrows,
including the permitted mixed arrows"; aec.tex 4070 "Uniqueness and transitivity of free extension
prove the assertion for pointed arrows"). Restated Dec 8 (interpretation, not a repair of the
English
proof): "freely" is the tied free lift of Theorem 6.10 across levels (`General.IsTiedFreeMixed`; the
untied `IsFreeLift` is degenerate, `AEC/Audit/FreeFromVacuous.lean`) together with "it is its free
lift", i.e. the lift restricts to `p^B`; the restriction to `B` is computed in a section at `B`'s
level
(aec.tex 2802), and `p^B`, `p^{B'}` are realized at their bases' levels as in the uniqueness clause.
The lift is `p^{B'}` itself (existence clause). -/
theorem infra_10_6_pB_lift (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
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
  intro μ ν hμ hν B B' f hf q hsing hqν hq hqx
  obtain ⟨q', hq'ν, ⟨hs'⟩, hq', hq'x⟩ := infra_10_6_pB_exist K D hD hD0 W hW hlev hne C hPS ν hν B'
  let e : q.idx ≃ q'.idx := (Classical.choice hsing).trans hs'.symm
  refine ⟨q', e, hq'ν, hq', hq'x,
    infra_10_6_pB_lift_tied K D hD hD0 W hW hlev hne C hPS μ ν hμ hν B B' f hf q q' e hsing hqν
      hq'ν hq hq' hqx hq'x,
    infra_10_6_pB_lift_section K D hD hD0 W hW hlev hne C hPS μ ν hμ hν B B' f hf q q' e hsing hqν
      hq'ν hq hq' hqx hq'x⟩

end
end AEC
