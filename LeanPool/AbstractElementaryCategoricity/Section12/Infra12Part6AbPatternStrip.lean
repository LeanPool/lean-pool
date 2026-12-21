/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbPattern
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbSide

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:405-408
- step: for z with positions in S ∪ V, a query moved outside V keeping its comparisons with the
  positions of z in S and its side of V has the same natural diagram jointly with z.
- excerpt: aec.tex 4762 "The joint order pattern of the supports of (z, q) agrees with that of (z,
  q'): comparisons to T ∩ S are retained, and comparisons to T ∩ V are forced by the retained side
  of the convex strip."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_pattern_strip (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) {J : Type u} [LinearOrder J] [Nonempty J] (V S : Set J)
    (hV : V.OrdConnected) {α κ : Type u}
    (z : α → SupportTerm E.lab E.arity J) (hz : ∀ i a, (z i).pos a ∈ S ∨ (z i).pos a ∈ V)
    (r : κ → SupportTerm E.lab E.arity J) (hrV : ∀ k b, (r k).pos b ∉ V)
    (pos' : ∀ k, Fin (E.arity (r k).label) → J) (hmono : ∀ k, StrictMono (pos' k))
    (hpV : ∀ k b, pos' k b ∉ V)
    (hS : ∀ i a k b, (z i).pos a ∈ S → (((z i).pos a < (r k).pos b ↔ (z i).pos a < pos' k b) ∧
      ((r k).pos b < (z i).pos a ↔ pos' k b < (z i).pos a)))
    (hrr : ∀ k b l c, ((r k).pos b < (r l).pos c ↔ pos' k b < pos' l c))
    (hside : ∀ k b, ((∀ w ∈ V, (r k).pos b < w) ↔ (∀ w ∈ V, pos' k b < w)))
    (σ : Cardinal.{u}) (hσ : #(α ⊕ κ) ≤ σ) :
    SameNaturalDiagram K E D σ hσ (Sum.elim z r)
      (Sum.elim z (fun k => (⟨(r k).label, pos' k, hmono k⟩ : SupportTerm E.lab E.arity J))) := by
  refine infra_12_6_ab_pattern K E D z r pos' hmono (fun i a k b => ?_) hrr σ hσ
  rcases hz i a with hzS | hzV
  · exact hS i a k b hzS
  · rcases infra_12_6_ab_side hV (hrV k b) with hr | hr
    · have hp : ∀ w ∈ V, pos' k b < w := (hside k b).1 hr
      exact ⟨⟨fun h => absurd h (lt_asymm (hr _ hzV)), fun h => absurd h (lt_asymm (hp _ hzV))⟩,
        ⟨fun _ => hp _ hzV, fun _ => hr _ hzV⟩⟩
    · have hp : ∀ w ∈ V, w < pos' k b := by
        rcases infra_12_6_ab_side hV (hpV k b) with h | h
        · exact absurd (hr _ hzV) (lt_asymm ((hside k b).2 h _ hzV))
        · exact h
      exact ⟨⟨fun _ => hp _ hzV, fun _ => hr _ hzV⟩,
        ⟨fun h => absurd h (lt_asymm (hr _ hzV)), fun h => absurd h (lt_asymm (hp _ hzV))⟩⟩

end
end AEC
