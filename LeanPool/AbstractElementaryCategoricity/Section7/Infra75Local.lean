/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75BaseMatch

/-!
A forth step whose new points are one-step edge images of the current matched list is the
corresponding edge on the other side of that match.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

open Classical in
/-- `o` is the image of a current matched entry under one specified arrow. -/
def IsEdgeOfMatch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (Y : SystemObject K S) {idx : Type u}
    (full : idx → Occurrence K S Y) (o : Occurrence K S Y) : Prop :=
  ∃ k : idx, ∃ j : S.Vertex, ∃ hs : S.specified (full k).1 j,
    o = ⟨j, Y.edge hs (full k).2⟩

open Classical in
theorem sameGalois_reindex_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ τ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (f : τ → Occurrence K S (W.asSystem hμ Y))
    (f₂ : τ → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c f)))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ f₂)))
      (Equiv.refl _) (Equiv.refl _))
    (φ : κ → τ) :
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c (f ∘ φ))))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ (f₂ ∘ φ))))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro t
  cases t with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr s =>
    cases s with
    | inl i =>
      have hv := hval (Sum.inr (Sum.inl i))
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      have hv := hval (Sum.inr (Sum.inr (φ i)))
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv

open Classical in
theorem infra_75_forth_edge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
    (hedge : ∀ i, IsEdgeOfMatch (W.asSystem hμ Y) (seqJoint b c) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
  let edgeIdx := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
  let edgeY : edgeIdx → Occurrence K S (W.asSystem hμ Y) :=
    fun p => ⟨p.2.val, (W.asSystem hμ Y).edge p.2.property (full p.1).2⟩
  let edgeY₂ : edgeIdx → Occurrence K S (W.asSystem hμ Y₂) :=
    fun p => ⟨p.2.val,
      (W.asSystem hμ Y₂).edge (hvtx p.1 ▸ p.2.property) (full₂ p.1).2⟩
  let φ : κ → edgeIdx := fun i =>
    ⟨Classical.choose (hedge i),
      ⟨Classical.choose (Classical.choose_spec (hedge i)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hedge i)))⟩⟩
  have hd : d = edgeY ∘ φ := by
    funext i
    simpa [edgeY, φ] using
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hedge i)))
  have htail :=
    sameGalois_reindex_tail W incl hincl incl₂ hincl₂ b b₂ c c₂ edgeY edgeY₂
      (match_append_edges W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch) φ
  refine ⟨edgeY₂ ∘ φ, ?_⟩
  rw [hd]
  exact htail

open Classical in
theorem infra_75_back_edge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
    (hedge : ∀ i, IsEdgeOfMatch (W.asSystem hμ Y₂) (seqJoint b₂ c₂) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
  let edgeIdx := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
  let edgeY : edgeIdx → Occurrence K S (W.asSystem hμ Y) :=
    fun p => ⟨p.2.val, (W.asSystem hμ Y).edge p.2.property (full p.1).2⟩
  let edgeY₂ : edgeIdx → Occurrence K S (W.asSystem hμ Y₂) :=
    fun p => ⟨p.2.val,
      (W.asSystem hμ Y₂).edge (hvtx p.1 ▸ p.2.property) (full₂ p.1).2⟩
  let φ : κ → edgeIdx := fun i =>
    let k := Classical.choose (hedge i)
    let j := Classical.choose (Classical.choose_spec (hedge i))
    let hs₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hedge i)))
    ⟨k, ⟨j, (hvtx k).symm ▸ hs₂⟩⟩
  have hd : d = edgeY₂ ∘ φ := by
    funext i
    have ho := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hedge i)))
    simpa [edgeY₂, φ] using ho
  have htail :=
    sameGalois_reindex_tail W incl hincl incl₂ hincl₂ b b₂ c c₂ edgeY edgeY₂
      (match_append_edges W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch) φ
  refine ⟨edgeY ∘ φ, ?_⟩
  rw [hd]
  exact htail

end
end AEC
