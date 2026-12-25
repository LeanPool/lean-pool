/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.CubeScheme
public import LeanPool.AbstractElementaryCategoricity.Section8.FixedPrefixPresentation

/-!
# Mark-preserving boundary maps (Definition 9.4, Section 9 arrow convention)

Definition 9.4 (aec.tex): "A boundary map `h : ∂J → ∂K` is a compatible family of arrows
`h_s : P_s J → P_s K` of `C_{|s|}` for proper `s`." By the Section 9 preamble the arrows of
`C_{|s|}` are the componentwise strong system embeddings *preserving the specified
distinguished data*. A `BoundaryMap` records only the compatible strong face maps; this file adds
the mark clause. The marks of the projection `P_s J` are the marks of `J` located at vertices
`t ⊆ s`, so a compatible family of mark-preserving face arrows is the same as compatible strong
face maps that carry the marks of `J` located at proper vertices, label by label, bijectively onto
the marks of `K` located at proper vertices (`BoundaryMap.PreservesMarks`).

`BoundaryMap.preservesMarks_of_completion` shows that the clause is necessary for the conclusion
of Theorem 9.6: a completion through permitted arrows forces it.

Mark placement (board node `fid_96_mark_placement`): the clause reads the marks where
`C.markData` places them. For the iterated construction `CubeScheme.Increment` fixes these as
the two layers' marks plus the axis mark at their own vertices (`Increment.markIdx`), so the
clause is not vacuous; `MarkLayout.lean` transfers it to both layers.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

/-- The indices of the distinguished data (marks) of `X` located at a proper vertex. -/
abbrev CubeScheme.ProperMarkIdx (C : CubeScheme K n) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    (X : C.W.Object μ hμ) : Type u :=
  {i : C.markData.idx X // IsProper (C.markData.dat X i).1.down}

/-- **Definition 9.4, mark clause.** The face maps of `h` carry the marks of `J` at proper
vertices onto the marks of `Kf` at proper vertices, bijectively and matching labels. Together
with the strong compatible face maps of `BoundaryMap`, these are exactly compatible families of
arrows `h_s : P_s J → P_s Kf` of the projected marked schemes `C_{|s|}`. -/
def BoundaryMap.PreservesMarks (C : CubeScheme K n) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
    {J Kf : C.W.Object μ hμ} (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf)) : Prop :=
  ∃ σ : C.ProperMarkIdx J ≃ C.ProperMarkIdx Kf, ∀ i,
    C.markData.lab Kf (σ i).val = C.markData.lab J i.val ∧
      C.boundaryOcc Kf _ (h.onFace i.property (C.markData.dat J i.val).2) =
        C.markData.dat Kf (σ i).val

/-- Restrict a full cube arrow to its proper faces. -/
def CubeScheme.boundaryMap (C : CubeScheme K n)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    {X : C.W.Object μ hμ} {Y : C.W.Object ν hν}
    (f : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hν Y)) :
    BoundaryMap K (C.faces hμ X) (C.faces hν Y) where
  onFace := fun {s} _ => f.onVertex ⟨s⟩
  onFace_strong := fun {s} _ => f.onVertex_strong ⟨s⟩
  compat _ _ hst := f.comm hst

theorem BoundaryMap.PreservesMarks.comp {C : CubeScheme K n}
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {X Y Z : C.W.Object μ hμ}
    {f : BoundaryMap K (C.faces hμ X) (C.faces hμ Y)}
    {g : BoundaryMap K (C.faces hμ Y) (C.faces hμ Z)}
    (hf : f.PreservesMarks C) (hg : g.PreservesMarks C) :
    (f.comp g).PreservesMarks C := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hg
  refine ⟨σ.trans τ, fun i => ⟨(hτ (σ i)).1.trans (hσ i).1, ?_⟩⟩
  have move : ∀ (o : Occurrence K _ (C.W.asSystem hμ X)) (hp : IsProper o.1.down)
      (o' : Occurrence K _ (C.W.asSystem hμ Y)) (hp' : IsProper o'.1.down),
      C.boundaryOcc Y _ (f.onFace hp o.2) = o' →
      C.boundaryOcc Z _ ((f.comp g).onFace hp o.2) =
        C.boundaryOcc Z _ (g.onFace hp' o'.2) := by
    rintro o hp o' hp' rfl
    rfl
  exact (move _ i.property _ (σ i).property (hσ i).2).trans (hτ (σ i)).2

theorem CubeScheme.IsMarked.label_injective {C : CubeScheme K n} (hC : C.IsMarked)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ) :
    Function.Injective (C.markData.lab X) := by
  obtain ⟨ι, l, hl, labels⟩ := DDFixedPres.objectLabels hC.ddFixed hC.arrows
  obtain ⟨e, he⟩ := labels X
  intro i j hij
  apply e.injective
  apply hl
  rw [← he i, hij, he j]

/-- The mark clause is necessary for Theorem 9.6: if `toJ`, `toK` preserve the specified
distinguished data and `toJ` restricts to `toK ∘ h` on every proper projection, then `h`
preserves the marks. -/
theorem BoundaryMap.preservesMarks_of_completion (C : CubeScheme K n)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {J Kf Star : C.W.Object μ hμ}
    (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf))
    (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
    (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star))
    (hJ : C.markData.Preserves toJ) (hK : C.markData.Preserves toK)
    (hcomm : ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
      toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x)) :
    h.PreservesMarks C := by
  obtain ⟨σJ, hσJ⟩ := hJ
  obtain ⟨σK, hσK⟩ := hK
  -- `toK` sends the image of a proper mark of `J` to the image of a mark of `Kf`.
  have occ : ∀ (x : Occurrence K (cubeShape.{u} n) (C.W.asSystem _ J))
      (hs : IsProper x.1.down),
      toK.mapOcc (C.boundaryOcc Kf _ (h.onFace hs x.2)) = toJ.mapOcc x := by
    rintro ⟨⟨v⟩, x⟩ hs
    exact congrArg (Sigma.mk _) (hcomm v hs x).symm
  have key : ∀ i : C.ProperMarkIdx J,
      toK.mapOcc (C.boundaryOcc Kf _ (h.onFace i.property (C.markData.dat J i.val).2)) =
        toK.mapOcc (C.markData.dat Kf (σK.symm (σJ i.val))) := by
    intro i
    rw [(hσK _).2, Equiv.apply_symm_apply, ← (hσJ i.val).2]
    exact occ _ i.property
  have keq : ∀ i : C.ProperMarkIdx J,
      C.boundaryOcc Kf _ (h.onFace i.property (C.markData.dat J i.val).2) =
        C.markData.dat Kf (σK.symm (σJ i.val)) :=
    fun i => toK.mapOcc_injective (key i)
  -- The symmetric statement, for marks of `Kf` at proper vertices.
  have vtx : ∀ i : C.ProperMarkIdx J,
      (C.markData.dat Kf (σK.symm (σJ i.val))).1 = (C.markData.dat J i.val).1 := by
    intro i
    rw [← keq i]
    rfl
  have vtxK : ∀ j : C.markData.idx Kf,
      (C.markData.dat J (σJ.symm (σK j))).1 = (C.markData.dat Kf j).1 := by
    intro j
    have h1 := congrArg Sigma.fst (hσJ (σJ.symm (σK j))).2
    have h2 := congrArg Sigma.fst (hσK j).2
    simp only [SystemArrow.mapOcc_fst, Equiv.apply_symm_apply] at h1 h2
    rw [h1, ← h2]
  refine ⟨{ toFun := fun i => ⟨σK.symm (σJ i.val), by rw [vtx i]; exact i.property⟩
            invFun := fun j => ⟨σJ.symm (σK j.val), by rw [vtxK j.val]; exact j.property⟩
            left_inv := fun i => by ext; simp
            right_inv := fun j => by ext; simp }, fun i => ⟨?_, keq i⟩⟩
  change C.markData.lab Kf (σK.symm (σJ i.val)) = C.markData.lab J i.val
  have := (hσK (σK.symm (σJ i.val))).1
  rw [Equiv.apply_symm_apply] at this
  rw [← this, (hσJ i.val).1]

theorem CubeScheme.boundaryMap_preservesMarks (C : CubeScheme K n)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {X Y : C.W.Object μ hμ}
    (f : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hμ Y))
    (hf : C.markData.Preserves f) : (C.boundaryMap f).PreservesMarks C := by
  apply BoundaryMap.preservesMarks_of_completion C (C.boundaryMap f)
    f (SystemArrow.refl _) hf
  · exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · intro s hs x
    rfl

end
end AEC
