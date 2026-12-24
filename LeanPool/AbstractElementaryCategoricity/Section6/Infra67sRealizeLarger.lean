/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sAmalgamAtMu
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sRealizeBack

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, first assertion
- step: a level-`ν` extension `A → B` embeds over `A` into any level-`μ` object `N` receiving `A`,
  for sufficiently closed `ν < μ`
- excerpt: aec.tex 2664 "Corollary 6.7 (Realization into a larger level). Let ν < µ be sufficiently
  closed eligible levels. If A → B are ν-objects and A → N is an arrow into a µ-object, then there
  is an arrow B → N extending the given arrow on A."
- note: Section 6 is stated for a scheme C (aec.tex 2643 "At sufficiently closed levels, C has
  amalgamation"); the single-model form is `corollary_6_7`. Used by `infra_79s_id_testing` (aec.tex
  2802 "A type over an object at a smaller eligible level is computed in a section of that level;
  Corollary 6.7 makes this independent of the section"). Replaces the deleted leaf
  `infra_79s_mixed_amalgam` (amalgamation of hosts above the base level), which the paper does not
  assert (aec.tex 457). Interpretation, not a repair. Proof (eventual.pdf p.43): a level-`µ`
  amalgam of `B` and `N` over `A` (`infra_67s_amalgam_at_mu`, "Perform the compact placement in a
  chart of N"), then "Saturation at µ therefore realizes their whole joint diagram back in the
  actual N" (`infra_67s_realize_back`); interpretation of the proof route, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Corollary 6.7, first assertion, for a working scheme.** At sufficiently closed eligible
levels `ν < μ` (an eligible subclass of the Convention 5.3 class `T5`), an arrow `f : A → B` of
level-`ν` objects and an arrow `i : A → N` into a level-`μ` object give an arrow `g : B → N`
with `f ≫ g = i`. -/
theorem infra_67s_realize_larger {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
      ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
        (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
        W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
        ∃ g : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
          W.permitted (X := B) (Y := N) g ∧ f.comp g = i := by
  obtain ⟨T, hT, hamal⟩ := infra_67s_amalgam_at_mu W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν μ hνT hμT hν hμ hνμ A B N f i hf hi
  obtain ⟨Z, k, c, hk, hc, hcomm⟩ := hamal ν μ hνT hμT hν hμ hνμ A B N f i hf hi
  exact infra_67s_realize_back W hW hνμ f i k c hk hc hcomm

end
end AEC
