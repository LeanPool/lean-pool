/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftBase
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftFree
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftContinuity

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:526-528
- step: the lift of the marginal to a level-λ base, realized at level λ and tied-free over the
  image of X (Theorem 6.10, mixed levels); Definition 7.7 is a condition "at every sufficiently
  closed eligible level to which p is freely lifted", so the lift keeps it.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.9, the lift step (arbitrary scheme).** -/
theorem infra_79s_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X),
        (Finite p.idx ∨ (#p.idx < ν ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = ν →
        ∃ (B Y : W.Object l hl)
          (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
          (hι : W.permitted (X := X) (Y := B) ι)
          (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
          (hg : W.permitted (X := B) (Y := Y) g)
          (bq : p.idx → Occurrence K S (W.asSystem hl Y)),
          SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι ((asTuple g hg bq).restrict ι hι) (asTuple g hg bq)
            (Equiv.refl _) ∧
          (Finite p.idx ∨ General.SatisfiesContinuityTied Cl (asTuple g hg bq)) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_lift_base W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_lift_free W hW T5 hT5
  obtain ⟨T3, h3, H3⟩ := infra_79s_tied_congr W hW T5 hT5
  obtain ⟨T4, h4, H4⟩ := infra_79s_lift_continuity W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro ν l ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ hν hl hνl X p hp hpν
  have hsmall : #p.idx < ν := by
    rcases hp with hfin | ⟨hlt, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (W.eligible_infinite ν hν)
    · exact hlt
  obtain ⟨B, ι, hι⟩ := H1 ν l n1 l1 hν hl hνl X
  obtain ⟨Y, g, hg, bq, hgal, htied⟩ := H2 ν l n2 l2 hν hl hνl.le ι hι p hpν hsmall
  refine ⟨B, Y, ι, hι, g, hg, bq, hgal, ?_, ?_⟩
  · exact H3 ν l n3 l3 hν hl hνl.le ι hι p (asTuple g hg bq) (Equiv.refl _) rfl hsmall
      hgal htied
  · rcases hp with hfin | ⟨-, hc⟩
    · exact Or.inl hfin
    · exact Or.inr (H4 ν l n4 l4 hν hl hνl ι hι g hg p bq hsmall hc hgal htied)

end
end AEC
