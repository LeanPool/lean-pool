/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuRecursion

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i`, chains longer than the level
- excerpt: aec.tex 3036 "In uses at level µ, the chain has total size µ, in particular |δ| ≤ µ";
  3051 "For a list of total length at most the level, the assertion means that one amalgam
  identifies the entire lists"; 3058 "At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_common_long`
  (`infra_712u_good2`). The Lean `TupleList` allows empty entries, so a list of total size `< µ`
  may have `|δ| > µ`; all but at most `µ` indices are trivial (empty entry, onto steps on both
  chains, `infra_713s_wu_nontriv_card`), and the recursion `infra_713s_wu_recursion` keeps the
  common object at those steps (`infra_713s_wu_trivial_R`) and at limits where the system is
  constant (`infra_713s_wu_stable_R`), using the coherent union `infra_713s_wu_limit` over the
  cofinal nontrivial indices at the other limits (`infra_713s_wu_cof_R`). REPAIR OF STUB
  DECOMPOSITION: this case is the restriction of `infra_713s_wu_recursion`, which serves every
  length. Interpretation, not a repair of the English proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object, chains longer than the level (arbitrary scheme).** -/
theorem infra_713s_wu_long {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ → μ < #L.δ →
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
  obtain ⟨T, hT, H⟩ := infra_713s_wu_recursion W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L L' _ _ _ _ e ei hfin hsz hδ C C' hone
  exact H μ hμT hμ X L L' e ei hfin hsz C C' hone

end
end AEC
