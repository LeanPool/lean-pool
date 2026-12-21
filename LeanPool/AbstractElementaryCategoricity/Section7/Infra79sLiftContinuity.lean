/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the free lift keeps the continuity condition (Definition 7.7)
- excerpt: aec.tex 2928 "A bounded marginal type p satisfies the continuity condition used here if
  the following holds at every sufficiently closed eligible level to which p is freely lifted."
- proof: port of the single-model `infra_78_def77_transfer_lift`: on the same tail, a chain mark
  whose stage-0 restriction is the tied free lift of the lifted type along `B → X₀` is the tied
  free lift of `p` along `X → B → X₀` (transitivity, `infra_79s_tied_trans`), so Definition 7.7 for
  `p` applies. Interpretation, not a repair.
- note: piece of `infra_79s_lift`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The continuity condition of Definition 7.7 passes from `p` to its tied-free lift at a larger
  level. -/
theorem infra_79s_lift_continuity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ {X : W.Object ν hν} {B Y : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
        (hg : W.permitted (X := B) (Y := Y) g)
        (p : TupleOver K S W hν X) (bq : p.idx → Occurrence K S (W.asSystem hl Y)),
        #p.idx < ν → General.SatisfiesContinuityTied Cl p →
        SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι p (asTuple g hg bq) (Equiv.refl _) →
        General.SatisfiesContinuityTied Cl (asTuple g hg bq) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν l hνT hlT hν hl hνl X B Y ι hι g hg p bq hidx hp hgal hT0
  obtain ⟨T, hT, hTE, hTC, H⟩ := hp
  refine ⟨T, hT, hTE, hTC, fun μ' hμ' hle C g' hg' b e hbν hmix hst => ?_⟩
  have hm := infra_79s_tied_trans hW ι hι g' hg' p (asTuple g hg bq)
    (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) (Equiv.refl _) e hνl.le hle
    hT0 hmix
  exact H μ' hμ' (hνl.le.trans hle) C (SystemArrow.comp ι g') (W.comp ι g' hι hg') b
    ((Equiv.refl _).trans e) hbν hm hst

end
end AEC
