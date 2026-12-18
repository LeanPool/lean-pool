/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtPrechain
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtFree

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.12, existence of witnessing chains
- excerpt: aec.tex 3075 "Lemma 7.12 supplies witnesses for any actual list with the specified
  finite products and identifies their whole types."
- note: piece of `infra_713s_unique`; general-scheme form of `general_lemma_7_12` (one-vertex).
  Pre-decomposed (Dec 8) into `infra_713s_wt_prechain` (the chain in a common ambient) and
  `infra_713s_wt_free` (freeness of the marks), as `infra_712_existence_at_of_parts`; assembled
  sorry-free.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 7.12 (existence, arbitrary scheme): a bounded product-independent list has a
witnessing chain. -/
theorem infra_713s_witness {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        Nonempty (General.TiedListWitnessingChain L) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wt_prechain W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_wt_free W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI hsz
  obtain ⟨C, hC⟩ := H1 μ hμT.1 hμ X L hsz
  exact ⟨C.toChain (H2 μ hμT.2 hμ X L hPI hsz C hC)⟩

end
end AEC
