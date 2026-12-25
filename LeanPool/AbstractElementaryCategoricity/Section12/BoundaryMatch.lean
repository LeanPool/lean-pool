/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport

/-!
# The match invariant (15) of Theorem 12.2's active step

- result: Theorem 12.2 (Exact geometric boundary lifting), the match invariant (15)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:445-454
- step: definition: a bounded tuple match a⁻ ↦ a⁺ of the tops satisfies (15) when D^K(a⁻, b) =
  D^K(a⁺, h(b)) for every bounded occurrence-tagged boundary list b.
- excerpt: aec.tex 4774–4776 "Construct nested bounded tuple matches in alternating directions. The
  invariant for a match a⁻ ↦ a⁺ is D^K(a⁻, b) = D^K(a⁺, h(b)) for every bounded occurrence-tagged b
  in B⁻. (15) It includes the equality comparisons needed for a partial injection, and initially
  holds with the empty tuple by Lemma 12.3."
- note: INTERPRETATION (Dec 15): an occurrence-tagged boundary list is indexed as in Lemma 12.3
  (`occ i = ⟨s, x⟩`, x in the proper face s, read in the top through `X.le`), and h(b) is computed
  facewise by `h.onFace` (the union h of the compatible face maps, 4768); "bounded" is `#(α ⊕ γ) <
  µ` for the joint list, and the K-diagram is `SD.same` at every infinite bound σ of the list
  length, exactly as in Lemma 12.3's conclusion.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The match invariant (15)** (aec.tex 4774): the match `a ↦ b` of tuples of the two tops has
the same joint K-diagram as its image together with every bounded occurrence-tagged boundary
list and the facewise image of that list. -/
def BoundaryMatch {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) {α : Type u} (a : α → (X.vertex Finset.univ).carrier)
    (b : α → (Y.vertex Finset.univ).carrier) : Prop :=
  ∀ {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier),
    #(α ⊕ γ) < μ →
    ∀ (σ : Cardinal.{u}) (hσ : #(α ⊕ γ) ≤ σ) (_hσinf : aleph0 ≤ σ)
      (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
      (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
      SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
        (Sum.elim a (fun i => X.le (Finset.subset_univ _) (occ i).2))
        (Sum.elim b (fun i => Y.le (Finset.subset_univ _)
          (h.onFace (occ i).1.val (occ i).1.property (occ i).2)))


namespace PrescribedBoundaryIso

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
  {X Y : GeometricSystem K n L}

/-- The inverse of a prescribed boundary isomorphism (aec.tex 4784 "using h⁻¹"). -/
noncomputable def symm (h : PrescribedBoundaryIso K X Y) : PrescribedBoundaryIso K Y X where
  onFace s hs := (h.onFace s hs).symm
  onFace_strong s hs := strong_of_equiv K _ (Y.inK s)
  comm s t hs ht hst := by
    refine DFunLike.ext _ _ fun y => ?_
    have H := congrArg (fun f => f ((h.onFace s hs).symm y)) (h.comm s t hs ht hst)
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
      Language.Equiv.apply_symm_apply] at H
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [← H, Language.Equiv.symm_apply_apply]

@[simp] theorem symm_onFace (h : PrescribedBoundaryIso K X Y) (s : Finset (Fin n))
    (hs : s ≠ Finset.univ) : h.symm.onFace s hs = (h.onFace s hs).symm := rfl

theorem isPointed_symm {D : MinimalData K} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    {h : PrescribedBoundaryIso K X Y} (hP : h.IsPointed PX PY) : h.symm.IsPointed PY PX := by
  intro s hs a
  rw [symm_onFace, ← hP s hs a, Language.Equiv.symm_apply_apply]

end PrescribedBoundaryIso

namespace BoundaryMatch

variable {K : AbstractElementaryClass.{u}} {SD : StableDiagram K} {n : ℕ}
  {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} {h : PrescribedBoundaryIso K X Y}
  {μ : Cardinal.{u}} {α : Type u} {a : α → (X.vertex Finset.univ).carrier}
  {b : α → (Y.vertex Finset.univ).carrier}

/-- The invariant (15) for `h` gives it for `h⁻¹` with the two sides interchanged. -/
theorem symm (hab : BoundaryMatch SD h μ a b) : BoundaryMatch SD h.symm μ b a := by
  intro γ occ hlt σ hσ hσinf hY hX
  have H := hab (fun i => ⟨(occ i).1, (h.onFace (occ i).1.val (occ i).1.property).symm (occ i).2⟩)
    hlt σ hσ hσinf hX hY
  simp only [Language.Equiv.apply_symm_apply] at H
  exact SD.symm hσ _ _ hX hY _ _ H

/-- The invariant (15) for `h⁻¹` with the sides interchanged gives it for `h`. -/
theorem of_symm (hba : BoundaryMatch SD h.symm μ b a) : BoundaryMatch SD h μ a b := by
  intro γ occ hlt σ hσ hσinf hX hY
  have H := hba (fun i => ⟨(occ i).1, h.onFace (occ i).1.val (occ i).1.property (occ i).2⟩)
    hlt σ hσ hσinf hY hX
  simp only [PrescribedBoundaryIso.symm_onFace, Language.Equiv.symm_apply_apply] at H
  exact SD.symm hσ _ _ hY hX _ _ H

end BoundaryMatch

end
end AEC
