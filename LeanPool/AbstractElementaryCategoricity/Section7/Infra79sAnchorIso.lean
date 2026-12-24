/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: bounded diagram homogeneity gives an isomorphism carrying anchors
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal
  with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_anchor_iso (W.diagram_preserved,
  W.diagram_iso).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Bounded diagram homogeneity: two bounded lists of level-`ℓ` objects with the same images in
a common object are matched by a structural isomorphism. -/
theorem infra_79s_anchor_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ℓ μ : Cardinal.{u}} {hℓ : ℓ ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (X A : W.Object ℓ hℓ) (C : W.Object μ hμ)
    (gX : SystemArrow K S (W.asSystem hℓ X) (W.asSystem hμ C))
    (gA : SystemArrow K S (W.asSystem hℓ A) (W.asSystem hμ C))
    (hgX : W.permitted (X := X) (Y := C) gX) (hgA : W.permitted (X := A) (Y := C) gA)
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hℓ X))
    (ys : α → Occurrence K S (W.asSystem hℓ A)) (hαℓ : #α < ℓ) (hαμ : #α < μ)
    (himg : ∀ i, (⟨(xs i).1, gX.onVertex (xs i).1 (xs i).2⟩ : Occurrence K S (W.asSystem hμ C)) =
      ⟨(ys i).1, gA.onVertex (ys i).1 (ys i).2⟩) :
    ∃ φ : SystemArrow K S (W.asSystem hℓ X) (W.asSystem hℓ A),
      W.IsStructIso (X := X) (Y := A) φ ∧
      ∀ i, ys i = ⟨(xs i).1, φ.onVertex (xs i).1 (xs i).2⟩ := by
  have h1 := W.diagram_preserved X C gX hgX xs hαℓ hαμ
  have h2 := W.diagram_preserved A C gA hgA ys hαℓ hαμ
  have he : (fun i => (⟨(xs i).1, gX.onVertex (xs i).1 (xs i).2⟩ :
      Occurrence K S (W.asSystem hμ C))) = fun i => ⟨(ys i).1, gA.onVertex (ys i).1 (ys i).2⟩ :=
    funext himg
  rw [he] at h1
  exact (W.diagram_iso X A xs ys hαℓ).1 (W.diagram_trans _ _ _ _ _ _ h1 (W.diagram_symm _ _ _ _ h2))

end
end AEC
