/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWpList
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWpTransfer

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the products of a mark with finite selections of earlier marks, from product independence
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A:
  its products with finite selections of previous marks are still the original ones, since arrows
  preserve types."
- note: piece of `infra_713s_wf_step`; general-scheme counterpart of `infra_712_products`
  (Lemma712Products.lean: level copies of the partial products, Proposition 6.12
  symmetry/associativity). Stub (Dec 8), split: `infra_713s_wp_list` (products in the list) and
  `infra_713s_wp_transfer` (transfer to the chain marks); assembled (Dec 8) as the counterpart of
  `infra_712_products_of_L`: marks and entries coincide in the top (`mark_spec`, `comm_A`), one
  amalgam each, then `infra_713s_wp_transfer`; no truncation is needed (the products are over `A`).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) products below a mark (scheme).** -/
theorem infra_713s_wf_products (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ (C : General.TiedListPreChain L) (i : L.δ),
          C.prodBelow (C.markTuple i) (i : WithTop L.δ) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wp_list W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wp_transfer W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI C i n ix hinj hlt
  have H := H1 μ hμT.1 hμ X L hPI i n ix hinj (fun s => WithTop.coe_lt_coe.1 (hlt s))
  have hincl : ∀ v, (C.toTop.onVertex v).comp
      ((SystemArrow.comp (C.into ⊤) (SystemArrow.refl _)).onVertex v) =
      (C.listToTop.onVertex v).comp (L.incl.onVertex v) := fun v => C.comm_A v
  have hfs : Finite (Σ s : Fin n, L.indexAt (ix s)) := by
    have := fun s : Fin n => L.finite_each (ix s)
    infer_instance
  refine H2 μ hμT.2 hμ (p := L.one i) (q := L.subConcat n ix) (J := General.consJoint L i n ix)
    (p' := (C.markTuple i).restrict (C.into ⊤) (C.into_arrow ⊤))
    (q' := C.selectionOver (C.markTuple i) n ix) (J' := C.jointWith (C.markTuple i) n ix)
    (e := Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (by rintro (a | b) <;> rfl) ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (L.finite_each i) hfs ?_ H
  · exact ⟨μ, hμ, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, hincl,
      fun k => C.mark_spec i k⟩
  · exact ⟨μ, hμ, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, hincl,
      fun k => C.mark_spec (ix k.1) k.2⟩
  · refine ⟨μ, hμ, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, hincl, ?_⟩
    rintro (k | ⟨s, a⟩)
    · exact C.mark_spec i k
    · exact C.mark_spec (ix s) a
  · have := L.finite_each i
    exact inferInstanceAs (Finite (L.indexAt i ⊕ Σ s : Fin n, L.indexAt (ix s)))

end
end AEC
