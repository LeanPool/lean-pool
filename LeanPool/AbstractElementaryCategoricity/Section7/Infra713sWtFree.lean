/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfStep

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: freeness of the marks: in an all-dominated pre-chain of a product-independent list each
  mark is free over its stage from A
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A:
  its products with finite selections of previous marks are still the original ones, since arrows
  preserve types."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart
  of `infra712FreeMarksStatement` (Lemma 7.11 for the truncated chain, with the products from
  product independence). Assembled (Dec 8) by well-founded induction over `L.δ` from
  `infra_713s_wf_step` (Lemma 7.11 on the pre-chain `infra_713s_wf_claim` with `x = bᵢ`, products
  `infra_713s_wf_products`).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) freeness of the marks (scheme).** -/
theorem infra_713s_wt_free (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ C : General.TiedListPreChain L, C.AllDominatedIncrement → ∀ i, C.FreeAt i := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_step W hW T5 hT5
  refine ⟨T1, h1, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI hsz C hC i
  induction i using WellFoundedLT.induction with
  | _ i ih => exact H1 μ hμT hμ X L hPI C hC i ih

end
end AEC
