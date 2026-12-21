/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionSurjectivity

/-!
- result: Corollary 9.2 (Lifting an extension of a projection)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:153-160
- step: Under the hypotheses of Proposition 9.1, let $X$ and $Z$ be at the same eligible level, and
  let $PX \to Z$ be an arrow.
- excerpt: Under the hypotheses of Proposition 9.1, let $X$ and $Z$ be at the same eligible level,
  and let $PX \to Z$ be an arrow. There are a $C$-extension $X \to X^{\ast}$ and a $D$-arrow $Z \to
  PX^{\ast}$ whose composite on $PX$ is the projection of $X \to X^{\ast}$.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Corollary 9.2 core.** "Under the hypotheses of Proposition 9.1" includes the Convention 5.3
input `T5`, and the conclusion holds on a refined tail `T` with `EligibleSubclass T5 T`, as in
`proposition_9_1`.

Proof: instead of the paper's ω-chain of type realizations, embed the whole of `Z` at once.
Lift `X` to `L` at a larger level `l ∈ T`; Corollary 6.7 (`infra_67s_realize_larger` in `D`)
extends `P X → P L` along `f` to `k : Z → P L`. Cutting `L` down in `C` to a level-`μ` section
containing the retained image of `Z` (`SchemeProjection.sectionContaining`) gives `X → X*` and
`Z → P X*` over `P X`. -/
theorem infra_9_2_above {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (_hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (Z : D.Object μ (P.levels (Tail.mem hT hμ)))
        (f : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ Z)),
        D.permitted (X := P.obj X) (Y := Z) f →
        ∃ (Xs : C.Object μ (Tail.mem hT hμ))
          (g : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Xs))
          (hg : C.permitted (X := X) (Y := Xs) g)
          (h : SystemArrow K S' (D.asSystem _ Z) (D.asSystem _ (P.obj Xs))),
          D.permitted (X := Z) (Y := P.obj Xs) h ∧
          ∀ v, (h.onVertex v).comp (f.onVertex v) = (P.arr X Xs g hg).onVertex v := by
  have hT5D : EligibleSubclass D.eligible T5 := ⟨fun _ h => P.levels (hT5.1 h), hT5.2⟩
  obtain ⟨T, hT, extend⟩ := infra_67s_realize_larger D hD T5 hT5D
  have hTail : Tail C.eligible T := ⟨fun _ h => hT5.1 (hT.1 h), hT.2.1⟩
  refine ⟨T, hT, hTail, ?_⟩
  intro μ hμT X Z f hf
  obtain ⟨l, hlbig, hlT⟩ := hT.2.1 (Order.succ μ)
  have hμl : μ < l := (Order.lt_succ μ).trans_le hlbig
  have hl : l ∈ C.eligible := hT5.1 (hT.1 hlT)
  obtain ⟨L, i, hi⟩ := C.liftBase hC (Tail.mem hTail hμT) hl hμl X
  obtain ⟨k, hk, hfk⟩ := extend μ l hμT hlT _ _ hμl _ Z (P.obj L) f (P.arr X L i hi)
    hf (P.arr_permitted X L i hi)
  obtain ⟨Y, g, hg, j, hj, hfj⟩ := P.sectionContaining hC hμl.le i hi f k hk hfk
  exact ⟨Y, g, hg, j, hj, fun v => congrArg (fun F => F.onVertex v) hfj⟩

end
end AEC
