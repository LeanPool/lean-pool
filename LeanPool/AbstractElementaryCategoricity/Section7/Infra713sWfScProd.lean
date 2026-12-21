/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfScBc

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor stage: x and b_i still have product over M_i
- excerpt: aec.tex 3060 "At a successor i + 1, the finite tuple (x, b_i) has product with every
  finite selection of earlier marks, by the finite product rules. The induction hypothesis applied
  to this tuple says that its joint type over M_i is free from A. Products lift freely by
  Proposition 6.12; hence x and b_i still have product over M_i."
- note: piece of `infra_713s_wf_succ`; general-scheme counterpart of `infra_711_succ_product`
  (`infra_711_succ_pair`, `infra_711_succ_base_change`). The freeness of `b_i` over `M_i` (a field
  of a witnessing chain, line 3053) is the hypothesis `C.FreeAt i0`. Assembled (Dec 8) as
  `infra_711_succ_product_of_parts`: the claim at `i` applied to `x` and to `(x, bᵢ)`
  (`infra_713s_wf_sc_pair`), then `infra_713s_wf_sc_bc`.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, successor: the product over `Mᵢ` (scheme).** -/
theorem infra_713s_wf_sc_prod (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
          (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ) (h : (i0 : WithTop L.δ) ⋖ j),
          C.FreeAt i0 → C.Claim (i0 : WithTop L.δ) →
          ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            General.IsProductTied
              ((x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)).restrict
                (C.step h.le) (C.step_arrow h.le))
              (General.infra75MarkOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (General.infra75JointOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_sc_pair W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wf_sc_bc W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ C hinc i0 j h hfr hCi x hfin hxν hprod
  have hfin' : Finite (infra713sPairUp C x i0).idx := by
    have : Finite x.idx := hfin
    have : Finite (L.indexAt i0) := L.finite_each i0
    change Finite (x.idx ⊕ (Σ _s : Fin 1, L.indexAt i0))
    infer_instance
  exact H2 μ hμT.2 hμ X L C hinc i0 j h hfr x hfin hxν hprod
    (hCi x hfin hxν (C.prodBelow_mono h.le hprod))
    (hCi _ hfin' hxν (H1 μ hμT.1 hμ X L C hinc i0 j h hfr x hfin hxν hprod))

end
end AEC
