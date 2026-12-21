/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:408-410
- step: moving query positions while keeping every comparison with the positions of a fixed tuple
  and among themselves gives the same natural diagram jointly with that tuple.
- excerpt: aec.tex 4762 "The pattern of (z*, q) likewise agrees with that of (z*, q'), because
  comparisons with T* were retained. Naturality ..."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_pattern (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) {I : Type u} [LinearOrder I] [Nonempty I] {α κ : Type u}
    (x : α → SupportTerm E.lab E.arity I) (r : κ → SupportTerm E.lab E.arity I)
    (pos' : ∀ k, Fin (E.arity (r k).label) → I) (hmono : ∀ k, StrictMono (pos' k))
    (hx : ∀ i a k b, ((x i).pos a < (r k).pos b ↔ (x i).pos a < pos' k b) ∧
      ((r k).pos b < (x i).pos a ↔ pos' k b < (x i).pos a))
    (hrr : ∀ k b l c, ((r k).pos b < (r l).pos c ↔ pos' k b < pos' l c))
    (σ : Cardinal.{u}) (hσ : #(α ⊕ κ) ≤ σ) :
    SameNaturalDiagram K E D σ hσ (Sum.elim x r)
      (Sum.elim x (fun k => (⟨(r k).label, pos' k, hmono k⟩ : SupportTerm E.lab E.arity I))) := by
  refine sameNaturalDiagram_of_pattern (K := K) (E := E) (D := D) _ _ ?_ ?_
  · rintro (i | k) <;> rfl
  · rintro (i | k) (j | l) a b ha hb ha' hb'
    · exact Iff.rfl
    · exact (hx i ⟨a, ha⟩ l ⟨b, hb⟩).1
    · exact (hx j ⟨b, hb⟩ k ⟨a, ha⟩).2
    · exact hrr k ⟨a, ha⟩ l ⟨b, hb⟩

end
end AEC
