/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRestrictType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:528-531
- step: Proposition 7.8 realizes the lifted type itself, so a realization of the same Galois type
  over B has the same restriction to X and is tied-free over X (Galois types are determined by
  diagrams, Theorem 6.6, at sufficiently closed levels).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.9, transport to Proposition 7.8's realization (arbitrary scheme).** -/
theorem infra_79s_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X), #p.idx < ν → p.ν ≤ l →
      ∀ {B Y U : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
        (hg : W.permitted (X := B) (Y := Y) g)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        (bq : p.idx → Occurrence K S (W.asSystem hl Y))
        (bU : p.idx → Occurrence K S (W.asSystem hl U)),
        SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι ((asTuple g hg bq).restrict ι hι) (asTuple g hg bq)
          (Equiv.refl _) →
        SameGaloisType (asTuple g hg bq) (asTuple f hf bU) (Equiv.refl _) (Equiv.refl _) →
        SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
        General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
          (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_galois_trans W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_tied_type W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν l ⟨n1, n2⟩ ⟨l1, l2⟩ hν hl hνl X p hsmall hpl B Y U ι hι g hg f hf bq bU hgal htied hBU
  refine ⟨H1 ν l n1 l1 hν hl hνl.le X p ((asTuple g hg bq).restrict ι hι)
    ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) rfl hpl le_rfl
    hsmall hgal (infra_79s_restrict_type ι hι hBU), ?_⟩
  exact H2 ν l n2 l2 hν hl hνl.le ι hι (asTuple g hg bq) (asTuple f hf bU) (Equiv.refl _) rfl rfl
    hsmall hBU htied

end
end AEC
