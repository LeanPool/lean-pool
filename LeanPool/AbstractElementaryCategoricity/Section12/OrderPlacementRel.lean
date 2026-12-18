/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralCompactPlacement
public import LeanPool.AbstractElementaryCategoricity.Section4.BlockInterchange
public import LeanPool.AbstractElementaryCategoricity.Section4.PlacedTesting
public import LeanPool.AbstractElementaryCategoricity.Section4.UniformTesting

/-!
# The natural diagram relation of an order presentation, for compact placement

- result: Theorem 12.2 (Exact geometric boundary lifting), Lemma 6.4's padded clause at an order
  presentation
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-468
- step: definition: two term lists have the same natural diagram (Definition 4.4) at every infinite
  bound; this relation has the properties used by the compact placement of Lemma 6.4 (Lemma 4.6
  block transpositions, order-pattern invariance, order embeddings, reindexing).
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old
  tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause";
  aec.tex 2593 "Let P be any chosen parameter set in a well-ordered presentation, with one fixed
  term representation for each parameter. ... For a padded order that need not be well-ordered, it
  suffices instead to have locally possible coherent prescriptions on every bounded subset and
  closure under the profile-count growth used in the proof."
- note: INTERPRETATION (Dec 15): the scheme of Lemma 6.4 is the order presentation E of the tiled
  presentations with the stable diagram of Proposition 4.2; its natural diagrams are Definition
  4.4's `SameNaturalDiagram`, required at every infinite bound (they agree at all bounds by
  `SameNaturalDiagram.relevel`). The padded-order engine is
  `PlacementRel.padded_compact_placement`, which already takes an arbitrary parameter set `A` with
  fixed term representations, as in the paper.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- Same natural diagram (Definition 4.4) at every infinite bound, for nonempty index orders. -/
def OrderPresentation.NatDiagAll (E : OrderPresentation K) (D : StableDiagram K)
    {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm E.lab E.arity I) (s : γ → SupportTerm E.lab E.arity I') : Prop :=
  ∀ (σ : Cardinal.{u}) (_hσinf : aleph0 ≤ σ) (hσ : #γ ≤ σ) [Nonempty I] [Nonempty I'],
    SameNaturalDiagram K E D σ hσ t s

namespace OrderPresentation.NatDiagAll

variable {E : OrderPresentation K} {D : StableDiagram K}

theorem nonempty_of_term {I : Type u} [LinearOrder I] {γ : Type u} [Nonempty γ]
    (t : γ → SupportTerm E.lab E.arity I) : Nonempty I :=
  let c := Classical.arbitrary γ
  ⟨(t c).pos ⟨0, E.arity_pos (t c).label⟩⟩

theorem of_isEmpty {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u} [IsEmpty γ]
    (t : γ → SupportTerm E.lab E.arity I) (s : γ → SupportTerm E.lab E.arity I') :
    E.NatDiagAll D t s := by
  intro σ _ hσ _ _
  exact sameNaturalDiagram_of_pattern t s (fun c => isEmptyElim c)
    (fun c => isEmptyElim c)

theorem of_one [CategoricalUnbounded K] {I I' : Type u} [LinearOrder I] [LinearOrder I']
    {γ : Type u}
    {t : γ → SupportTerm E.lab E.arity I} {s : γ → SupportTerm E.lab E.arity I'}
    {σ₀ : Cardinal.{u}} (hσ₀inf : aleph0 ≤ σ₀) {hσ₀ : #γ ≤ σ₀}
    (h : SameNaturalDiagram K E D σ₀ hσ₀ t s) : E.NatDiagAll D t s := by
  intro σ hσinf hσ _ _
  have := SameNaturalDiagram.relevel (K := K) (E := E) (D := D) hσ₀inf hσinf h hσ id
  exact this

theorem realize_eq {I I' : Type u} [LinearOrder I] [LinearOrder I']
    [Nonempty I] [Nonempty I'] {γ : Type u}
    {t : γ → SupportTerm E.lab E.arity I} {s : γ → SupportTerm E.lab E.arity I'}
    (h : E.NatDiagAll D t s) {c₁ c₂ : γ} (hs : E.realize (s c₁) = E.realize (s c₂)) :
    E.realize (t c₁) = E.realize (t c₂) := by
  obtain ⟨L, _, _, e, hcL⟩ := exists_large_extension E I (D.t (#γ ⊔ aleph0))
  obtain ⟨L', _, _, e', hcL'⟩ := exists_large_extension E I' (D.t (#γ ⊔ aleph0))
  have h1 := (h (#γ ⊔ aleph0) le_sup_right le_sup_left).along le_sup_right e e'
  have h2 := h1.same le_sup_right hcL hcL' (orderPresentation_obj_mem E L)
    (orderPresentation_obj_mem E L')
  have hs' : E.realize (SupportTerm.along e' (s c₁)) = E.realize (SupportTerm.along e' (s c₂)) := by
    rw [← E.realize_along, ← E.realize_along, hs]
  have ht := (D.preserves_atomic _ _ _ _ _ _ _ h2 c₁ c₂).2 hs'
  rw [← E.realize_along, ← E.realize_along] at ht
  exact (E.map e).injective ht

theorem of_realize_eq {I : Type u} [LinearOrder I] [Nonempty I] {γ : Type u}
    (t t' : γ → SupportTerm E.lab E.arity I) (h : ∀ c, E.realize (t c) = E.realize (t' c)) :
    E.NatDiagAll D t t' := fun _σ _ _hσ _ _ => sameNaturalDiagram_of_realize_eq t t' h

end OrderPresentation.NatDiagAll

/-- **The natural diagram relation of an order presentation** with the properties used by
compact placement (Lemma 6.4). -/
noncomputable def OrderPresentation.natPlacementRel [CategoricalUnbounded K]
    (E : OrderPresentation K)
    (D : StableDiagram K) : PlacementRel E.lab E.arity where
  R := fun t s => E.NatDiagAll D t s
  of_along := by
    intro X X' I I' _ _ _ _ γ t s e e' h σ hσinf hσ _ _
    have : Nonempty I := ⟨e (Classical.arbitrary X)⟩
    have : Nonempty I' := ⟨e' (Classical.arbitrary X')⟩
    exact sameNaturalDiagram_of_along e e' (h σ hσinf hσ)
  along := by
    intro X X' I I' _ _ _ _ γ t s e e' h σ hσinf hσ _ _
    rcases isEmpty_or_nonempty γ with hγ | hγ
    · exact OrderPresentation.NatDiagAll.of_isEmpty _ _ σ hσinf hσ
    · have := OrderPresentation.NatDiagAll.nonempty_of_term t
      have := OrderPresentation.NatDiagAll.nonempty_of_term s
      exact (h σ hσinf hσ).along hσinf e e'
  reindex := by
    intro I I' _ _ γ γ' t s ι h σ hσinf hσ _ _
    have h0 := h (#γ ⊔ aleph0) le_sup_right le_sup_left
    exact h0.relevel le_sup_right hσinf hσ ι
  refl := by
    intro I _ γ t σ hσinf hσ _ _
    exact sameNaturalDiagram_of_realize_eq t t (fun _ => rfl)
  symm := by
    intro I I' _ _ γ t s h σ hσinf hσ _ _
    exact sameNaturalDiagram_symm E D (h σ hσinf hσ)
  trans := by
    intro I I' I'' _ _ _ γ t s r h₁ h₂ σ hσinf hσ _ _
    rcases isEmpty_or_nonempty γ with hγ | hγ
    · exact OrderPresentation.NatDiagAll.of_isEmpty _ _ σ hσinf hσ
    · have := OrderPresentation.NatDiagAll.nonempty_of_term s
      exact (h₁ σ hσinf hσ).trans hσinf (h₂ σ hσinf hσ)
  pattern := by
    intro I₁ I₂ _ _ γ t t' hlab hpat σ hσinf hσ _ _
    exact sameNaturalDiagram_of_pattern t t' hlab hpat
  block := by
    intro I _ α β t s Rg ht hs σ hσinf hσ _ _
    exact lemma_4_6_blockRegions K E D σ hσ hσinf t s Rg ht hs

end
end AEC
