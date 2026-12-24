/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ProductAxioms
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part1Remaining

/-!
- result: Proposition 10.7 helper (avoiding form), scheme level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.13(3) primeness, aec.tex 3071 "There is an all-dominated object over X + b, and it
  embeds over these data into an actual ambient containing the given list."; Proposition 7.5(3),
  aec.tex 2888 "if a bounded tuple x has product with b over X, then tp(x/Y) is free from X";
  Lemma 10.1, nonalgebraicity of free lifts.
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: with `y` nonalgebraic over `X` and having product with `ys` over `X`, the all-dominated
  hull of `X + ys` placed inside `H` by primeness (`infra_10_7_prime_hull`) omits `y`. The earlier
  hypothesis "`y` outside the closure of `P(A)` and `ys`" is not in the paper and was replaced by
  the product hypothesis. The chain of `infra_10_7_st_chain` is now built by Lemma 7.12(1)
  directly; this file's `lamClosed_wide_lt` supplies its level bound.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Finite lists of points of `H`, read as tuples over `X` through `incl`. -/
noncomputable def pointsOver (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) {X H : SMObject K D.lam0}
    (incl : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 H))
    (hincl : (singleModelDataOfCategorical K).scheme.permitted (X := X) (Y := H) incl)
    {idx : Type u} (v : idx → H.model.carrier) :
    TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1 X :=
  asTuple (W := (singleModelDataOfCategorical K).scheme) (idx := idx) incl hincl
    (fun i => H.occ (v i))

theorem lamClosed_wide_lt (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    infra75Wide (singleModelDataOfCategorical K) ℵ₀ < D.lam0 := by
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hT := hD0.2.2.1 ℵ₀ le_rfl h0
  have hg : P.g ℵ₀ < D.lam0 := by
    have h1 : P.g ℵ₀ ≤ infra73Chi P ℵ₀ :=
      (le_add_right le_rfl).trans (le_max_right _ _)
    have h2 : infra73Chi P ℵ₀ < infra73H P ℵ₀ :=
      (Order.lt_succ _).trans_le' (le_max_right _ _)
    have h3 : infra73H P ℵ₀ < D.lam0 :=
      (Order.lt_succ _).trans_le' (le_max_right _ _) |>.trans_le hT.2
    exact h1.trans_lt (h2.trans h3)
  exact add_lt_of_lt h0.le h0 (add_lt_of_lt h0.le hg (P.ls_lt hμ))


end
end AEC
