/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sContFinite
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sContWhole

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:700-706
- step: For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of the
  fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the
  union by local character and transitivity. By the first assertion they determine its whole type
  at the union.
- note: general-scheme version of `infra_713_continuity_same_level` / `infra_713_continuity_up`
  (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132). Definition 7.7's level class (existential in `SatisfiesContinuityTied`) is the
  closure tail above `ℵ₀` intersected with the class of `infra_713s_cont_finite` (Proposition 6.13
  levels; aec.tex 2938 "a direct application of Proposition 6.13"). Interpretation, not a repair.
- excerpt: For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of
  the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the
  union by local character and transitivity. By the first assertion they determine its whole type
  at the union.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.13 (2) (arbitrary scheme).** The marked marginal `tp(b/X)` of a bounded
product-independent list of finite tuples satisfies Definition 7.7. -/
theorem infra_713s_continuity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        General.SatisfiesContinuityTied Cl L.whole := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_cont_finite W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_cont_whole W hW T5 hT5 Cl
  -- Definition 7.7's tail: closure-tail levels above `ℵ₀` that also lie in `T1` (Convention 5.3:
  -- the intersection of two eligible subclasses is an eligible subclass); the tail also lies in
  -- `T2`, where the whole-type step `infra_713s_cont_whole` holds (REPAIR OF STUB DECOMPOSITION)
  have hCl : EligibleSubclass T5 (testingClosed Cl (fun _ => 0)) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ :=
      general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 (fun _ => 0) κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  have hI := hCl.inter (h1.inter h2)
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz
  refine ⟨testingClosed Cl (fun _ => 0) ∩ (T1 ∩ T2), ⟨fun _ h => hT5.1 (hI.1 h), hI.2.1⟩, hI,
    fun _ h => h.1.1, ?_⟩
  intro μ' hμ' hle C' g hg b e hb ht hst
  exact H2 μ m2 hμ X L hPI hsz μ' _ hμ'.1.1 hμ'.2.2 hle C' g hg b e hb ht
    (H1 μ m1 hμ X L hPI hsz μ' _ hμ'.1.1 hμ'.2.1 hle C' g hg b e hb ht hst)

end
end AEC
