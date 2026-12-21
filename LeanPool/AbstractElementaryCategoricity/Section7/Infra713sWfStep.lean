/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfClaim
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfProducts

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: one freeness step: if the marks below i are free, so is b_i
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A:
  its products with finite selections of previous marks are still the original ones, since arrows
  preserve types."
- note: piece of `infra_713s_wt_free`; general-scheme counterpart of
  `infra_712_free_step_of_products`: Lemma 7.11 (`infra_713s_wf_claim`) at stage `i` with `x = bᵢ`
  (`markTuple`), products by `infra_713s_wf_products`. Proved (Dec 8). Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) one freeness step (scheme).** -/
theorem infra_713s_wf_step (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ C : General.TiedListPreChain L, C.AllDominatedIncrement →
          ∀ i : L.δ, (∀ k, k < i → C.FreeAt k) → C.FreeAt i := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_claim W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wf_products W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI C hC i hfree
  have hfin : Finite (L.indexAt i) := L.finite_each i
  exact H1 μ hμT.1 hμ X L C hC (i : WithTop L.δ)
    (fun k hk => hfree k (WithTop.coe_lt_coe.1 hk)) (C.markTuple i) hfin rfl
    (H2 μ hμT.2 hμ X L hPI C i)

end
end AEC
