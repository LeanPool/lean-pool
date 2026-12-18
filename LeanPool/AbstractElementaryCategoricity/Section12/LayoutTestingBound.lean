/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.NaturalDiagram

/-!
# Testing bound of a permitted parameter layout

- result: Lemma 12.6 (Realization using an unoccupied strip), permitted parameter layout
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:334-340
- step: definition: a testing bound g for a parameter layout B ⊆ E(J) with chosen representations:
  two placements of tuples of length at most σ in an order enlargement of J, together with a fixed
  tuple c of length at most τ, that agree on every query from B of size at most g(σ, τ) agree on
  every bounded query from B.
- excerpt: aec.tex 4750 "A permitted parameter layout means either a natural layout covered by
  Proposition 6.3 or a rationally tiled designated-part layout covered by Lemma 12.5. A bounded
  list of additional fixed parameters is allowed in either case. A testing bound for a permitted
  layout will always mean the bound supplied by the corresponding one of these two results."; 4822
  "Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same
  comparison over B together with the fixed tuple c if they agree on every parameter query from B
  of size at most g_A(σ, τ), with c retained as fixed data. Here σ and τ may be increased to
  infinite cardinals."
- note: INTERPRETATION (Dec 15): a permitted layout enters Lemma 12.6 (proof, aec.tex 4756–4766)
  only through its testing bound ("Choose a bounded test cardinal χ < µ at least the tuple length
  and the testing bound for this permitted layout"; "Both tuples have placed comparisons over the
  original permitted layout, so its testing bound gives equality on every bounded test"), with the
  retained old entries as bounded fixed data ("Include the old entries to be retained ... in the
  bounded fixed data of the layout"). The layout is therefore represented by its chosen
  representations q0 together with a testing bound in the form of Lemma 12.5's conclusion (fixed
  data c, infinite σ, one common enlargement, which two arbitrary enlargements amalgamate into);
  comparisons are at infinite bounds below µ ("every bounded test").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Testing bound of a parameter layout** (aec.tex 4750, 4822). -/
def LayoutTestingBound (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K)
    {J : Type u} [LinearOrder J] {B : Type u}
    (q0 : B → SupportTerm E.lab E.arity J) (μ : Cardinal.{u})
    (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) : Prop :=
  ∀ {Istar : Type u} [LinearOrder Istar] [Nonempty Istar] (incl : J ↪o Istar)
    {α β : Type u} (σ τ : Cardinal.{u}), aleph0 ≤ σ → #α ≤ σ → #β ≤ τ → σ < μ → τ < μ →
    ∀ (t s : α → SupportTerm E.lab E.arity Istar) (c : β → SupportTerm E.lab E.arity J),
    (∀ {ι : Type u} (q : ι → B) (_hq : #ι ≤ g σ τ) (h : #((α ⊕ β) ⊕ ι) ≤ σ + τ + g σ τ),
      SameNaturalDiagram K E D (σ + τ + g σ τ) h
        (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (q i))))
        (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (q i))))) →
    ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (h : #((α ⊕ β) ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
      SameNaturalDiagram K E D κ h
        (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (q i))))
        (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (q i))))

end
end AEC
