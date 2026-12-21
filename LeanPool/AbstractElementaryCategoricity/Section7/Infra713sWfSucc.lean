/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfScProd
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part5SchemeProductFree
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor stage: Proposition 7.5 on the all-dominated increment, then
  transitivity
- excerpt: aec.tex 3060 "Proposition 7.5, applied to the all-dominated increment M_{i+1}, makes
  x/M_{i+1} free from M_i. Transitivity makes it free from A."
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of
  `infra_711_successor_of_product`: `infra_713s_wf_sc_prod`,
  `general_proposition_7_5_scheme_product_free`, `infra_613s_trans`. Proved (Dec 8): port of
  `infra_711_successor_of_product` (the level form of 7.5(3) is
  `general_proposition_7_5_scheme_product_free`, whose mixed freeness is the tied one at equal
  levels). Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, successor stage (scheme).** -/
theorem infra_713s_wf_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
          (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ), (i0 : WithTop L.δ) ⋖ j →
          C.FreeAt i0 → C.Claim (i0 : WithTop L.δ) → C.Claim j := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_sc_prod W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := general_proposition_7_5_scheme_product_free W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ C hinc i0 j hij hfr hCi x hfin hxν hprod
  let xj := x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)
  have hP := H1 μ hμT.1 hμ X L C hinc i0 j hij hfr hCi x hfin hxν hprod
  have hb : #(L.indexAt i0) < μ := by
    have := L.finite_each i0
    exact (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ)
  have hx : #xj.idx < μ := by
    have : Finite xj.idx := hfin
    exact (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ)
  have h75 := H2 μ hμT.2 hμ (C.step hij.le) (C.step_arrow _) (C.mark i0 j hij.lt) hb
    (hinc i0 j hij) xj hxν hx hP
  have IH := hCi x hfin hxν (C.prodBelow_mono hij.le hprod)
  have hXA : General.IsTiedFree (C.into (i0 : WithTop L.δ))
      ((xj.restrict (C.step hij.le) (C.step_arrow _)).restrict (C.into _) (C.into_arrow _))
      (xj.restrict (C.step hij.le) (C.step_arrow _)) (Equiv.refl _) := by
    refine infra_713s_tiedFree_transport ?_ rfl (C.into_arrow _) (C.into_arrow _) IH
    refine (infra_713s_restrict_restrict x _ _ _ _ _ _ ?_).symm
    apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
  have htr := infra_613s_trans hW (C.into (i0 : WithTop L.δ)) (C.into_arrow _)
    (C.step hij.le) (C.step_arrow _) xj hXA h75
  refine infra_713s_tiedFree_transport rfl ?_ _ (C.into_arrow j) htr
  apply SystemArrow.ext; intro v; exact C.into_step _ v

end
end AEC
