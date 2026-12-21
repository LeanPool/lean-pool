/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuShort
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuLong

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i` and the final common ambient
- excerpt: aec.tex 3056-3058 "For uniqueness, let M_i^0, M_i^1 be the two witnessing chains. Build
  common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying
  all marks already processed. ... At limits, coherent unions give the required arrows. The final
  common ambient identifies every mark."
- note: piece of `infra_713s_witness_unique`; general-scheme port of `infra_712u_common`
  (`infra_712u_common_of_parts`): the case `|δ| ≤ µ` (`infra_713s_wu_short`) and the case
  `|δ| > µ` (`infra_713s_wu_long`). REPAIR OF STUB DECOMPOSITION (split of the recursion stub);
  interpretation, not a repair of the English proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object (arbitrary scheme).** Two witnessing chains of lists with
the same successive marginal types over `A` have a common level-`μ` object receiving both last
stages compatibly over `A` and identifying corresponding marks. -/
theorem infra_713s_wu_common {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_short W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wu_long W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hfin hsz C C' hone
  rcases le_or_gt #L.δ μ with hδ | hδ
  · exact H1 μ m1 hμ X L L' e ei hfin hsz hδ C C' hone
  · exact H2 μ m2 hμ X L L' e ei hfin hsz hδ C C' hone

end
end AEC
