/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part8Scheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLift
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTransport

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:524-529
- step: We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly
  with b, has isolation relative to b over A. The original anchors may be retained in A throughout
  that construction.
- note: general-scheme version of `infra_79_lift_isolate` / `infra_79_lift_isolate_bounded`
  (single-model). Section 7 preamble (aec.tex 2802): "Throughout this section, C is a working
  scheme in the sense of Definition 5.2." The bounded case is "More generally this holds for a
  bounded marginal satisfying Definition 7.7."
- excerpt: Choose a much larger eligible λ > ν and lift the type to a level-λ base by a
  presentation arrow. Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level
  λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b
  over A.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.9, lift and isolate (arbitrary scheme).** For `ν < λ` sufficiently closed and a
finite (or bounded, Definition 7.7) marginal `p` over `X` at `ν`: a presentation arrow
`ι : X → B` to level `λ`, a same-level extension `B ≤ U` and a realization `bU` of the lift of
`p`, tied-free over `ι[X]`, such that every `tp(bU, c/B)` with `|c| ≤ ν` is isolated relative to
`bU` (Proposition 7.8 at `λ` with `θ = ν`). -/
theorem infra_79s_lift_isolate {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X),
        (Finite p.idx ∨ (#p.idx < ν ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = ν →
        ∃ (B U : W.Object l hl)
          (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
          (hι : W.permitted (X := X) (Y := B) ι)
          (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
          (hf : W.permitted (X := B) (Y := U) f)
          (bU : p.idx → Occurrence K S (W.asSystem hl U)),
          SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
            (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hl U)), #J ≤ ν →
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple f hf (seqJoint bU c)) (Equiv.refl (p.idx ⊕ J)) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_lift W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := general_proposition_7_8_scheme W hW T5 hT5 Cl
  obtain ⟨T3, h3, H3⟩ := infra_79s_transport W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro ν l ⟨⟨n1, n2⟩, n3⟩ ⟨⟨l1, l2⟩, l3⟩ hν hl hνl X p hp hpν
  have hpl : p.ν ≤ l := hpν.le.trans hνl.le
  obtain ⟨B, Y, ι, hι, g, hg, bq, hgal, htied, hcont⟩ := H1 ν l n1 l1 hν hl hνl X p hp hpν
  have hsmall : #p.idx < ν := by
    rcases hp with hfin | ⟨hlt, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (W.eligible_infinite ν hν)
    · exact hlt
  have h78 : Finite (asTuple g hg bq).idx ∨
      (#(asTuple g hg bq).idx ≤ ν ∧ General.SatisfiesContinuityTied Cl (asTuple g hg bq)) := by
    rcases hcont with hfin | hc
    · exact Or.inl hfin
    · exact Or.inr ⟨hsmall.le, hc⟩
  obtain ⟨U, f, hf, bU, hgalU, hisoU⟩ := H2 l l2 hl B (asTuple g hg bq) ν
    (W.eligible_infinite ν hν) hνl h78 rfl
  obtain ⟨hgal', htied'⟩ := H3 ν l n3 l3 hν hl hνl X p hsmall hpl ι hι g hg f hf bq bU hgal htied
    hgalU
  exact ⟨B, U, ι, hι, f, hf, bU, hgal', htied', fun c hc => hisoU c hc⟩

end
end AEC
