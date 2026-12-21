/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfFirst
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfLimit
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfSucc

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11 on a pre-chain: the induction over the stages
- excerpt: aec.tex 3058 "Lemma 7.11. Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain over
  A for finite tuples (b_i)_{i < δ}. If a finite tuple x in an actual coupling has product over A
  with every finite selection of the accumulated b_i, then tp(x/M_δ) is free from A."; 3060
  "Induct on the stage."
- note: piece of `infra_713s_wt_free`; general-scheme counterpart of `claim_all` /
  `infra_711_at_level`, from `infra_713s_wf_first`, `infra_713s_wf_succ`, `infra_713s_wf_limit` by
  well-founded induction. Proved (Dec 8): port of `claim_all`. Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11 (scheme, pre-chain form).** -/
theorem infra_713s_wf_claim (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
          (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ j : WithTop L.δ, (∀ i : L.δ, (i : WithTop L.δ) < j → C.FreeAt i) → C.Claim j := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_limit W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wf_succ W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ C hC j
  induction j using WellFoundedLT.induction with
  | _ j IH =>
    intro hfree
    by_cases hmin : ∀ k, j ≤ k
    · exact infra_713s_wf_first C j hmin
    · by_cases hs : ∃ i, i ⋖ j
      · obtain ⟨i, hi⟩ := hs
        induction i using WithTop.recTopCoe with
        | top => exact absurd hi.lt not_top_lt
        | coe i0 =>
          exact H2 μ hμT.2 hμ X L C hC i0 j hi (hfree i0 hi.lt)
            (IH _ hi.lt (fun k hk => hfree k (hk.trans hi.lt)))
      · obtain ⟨k, hk⟩ := not_forall.1 hmin
        exact H1 μ hμT.1 hμ X L C j (fun i hi => hs ⟨i, hi⟩) ⟨k, not_le.1 hk⟩
          (fun i hi => IH i hi (fun k hk => hfree k (hk.trans hi)))

end
end AEC
