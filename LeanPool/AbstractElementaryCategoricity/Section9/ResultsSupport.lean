/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EmptiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMap
public import LeanPool.AbstractElementaryCategoricity.Section9.CubeScheme
public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMarks
public import LeanPool.AbstractElementaryCategoricity.Section9.IteratedIncrement
public import LeanPool.AbstractElementaryCategoricity.Section9.Projection
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagram

/-! # Results support -/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal


/-- An element of a proper projection of a face family (a boundary element). -/
abbrev BoundaryElt {K : AbstractElementaryClass.{u}} {n : ℕ} (J : FaceFamily K n) : Type u :=
  Σ s : {s : Set (Fin n) // IsProper s}, (J.obj s.val).carrier

/-- The induced function on occurrence-tagged boundary elements. -/
def BoundaryMap.mapBoundary {K : AbstractElementaryClass.{u}} {n : ℕ}
    {J Kf : FaceFamily K n} (h : BoundaryMap K J Kf) :
    BoundaryElt J → BoundaryElt Kf :=
  fun ⟨⟨s, hs⟩, x⟩ => ⟨⟨s, hs⟩, h.onFace hs x⟩

/-- A diagram comparison in a common extension descends to the two sources by
preservation along both permitted arrows and transitivity. -/
theorem WorkingScheme.diagramEq_of_common_extension
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S)
    {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {hρ : ρ ∈ W.eligible} {α : Type u}
    (X : W.Object μ hμ) (Y : W.Object ν hν) (Z : W.Object ρ hρ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hρ Z))
    (hf : W.permitted (X := X) (Y := Z) f)
    (g : SystemArrow K S (W.asSystem hν Y) (W.asSystem hρ Z))
    (hg : W.permitted (X := Y) (Y := Z) g)
    (xs : α → Occurrence K S (W.asSystem hμ X))
    (ys : α → Occurrence K S (W.asSystem hν Y))
    (hαμ : #α < μ) (hαν : #α < ν) (hαρ : #α < ρ)
    (h : W.DiagramEq (X := Z) (Y := Z)
      (fun i => f.mapOcc (xs i)) (fun i => g.mapOcc (ys i))) :
    W.DiagramEq (X := X) (Y := Y) xs ys := by
  have hfx := W.diagram_preserved X Z f hf xs hαμ hαρ
  have hgy := W.diagram_preserved Y Z g hg ys hαν hαρ
  have hfx' : W.DiagramEq (X := X) (Y := Z) xs (fun i => f.mapOcc (xs i)) := by
    simpa [SystemArrow.mapOcc] using hfx
  have hgy' : W.DiagramEq (X := Y) (Y := Z) ys (fun i => g.mapOcc (ys i)) := by
    simpa [SystemArrow.mapOcc] using hgy
  exact W.diagram_trans X Z Y xs (fun i => f.mapOcc (xs i)) ys hfx'
    (W.diagram_trans Z Z Y (fun i => f.mapOcc (xs i)) (fun i => g.mapOcc (ys i)) ys
      h (W.diagram_symm Y Z ys (fun i => g.mapOcc (ys i)) hgy'))

/-- Diagram equality depends only on the two lists as functions. -/
theorem WorkingScheme.diagramEq_congr
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {α : Type u}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    {xs xs' : α → Occurrence K S (W.asSystem hμ X)}
    {ys ys' : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys)
    (hx : ∀ i, xs i = xs' i) (hy : ∀ i, ys i = ys' i) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  obtain rfl : xs = xs' := funext hx
  obtain rfl : ys = ys' := funext hy
  exact h

/-- Diagram equality of two concatenated lists does not depend on the order of the summands. -/
theorem WorkingScheme.diagramEq_swap
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {α β : Type u}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    {a : α → Occurrence K S (W.asSystem hμ X)} {b : β → Occurrence K S (W.asSystem hμ X)}
    {a' : α → Occurrence K S (W.asSystem hν Y)} {b' : β → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) (Sum.elim a b) (Sum.elim a' b')) :
    W.DiagramEq (X := X) (Y := Y) (Sum.elim b a) (Sum.elim b' a') :=
  W.diagramEq_congr ((W.diagram_reindex X Y (Equiv.sumComm α β) _ _).1 h)
    (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)

/-- A permitted arrow preserves the diagram of a bounded list, in `mapOcc` form. -/
theorem WorkingScheme.diagramEq_mapOcc
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {α : Type u}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hf : W.permitted (X := X) (Y := Y) f)
    (xs : α → Occurrence K S (W.asSystem hμ X)) (hαμ : #α < μ) (hαν : #α < ν) :
    W.DiagramEq (X := X) (Y := Y) xs (fun i => f.mapOcc (xs i)) :=
  W.diagram_preserved X Y f hf xs hαμ hαν

/-- Factor a boundary map through a boundary map whose faces cover its images. -/
theorem BoundaryMap.factor {K : AbstractElementaryClass.{u}} {n : ℕ} {X Y Z : FaceFamily K n}
    (q : BoundaryMap K X Z) (k : BoundaryMap K Y Z)
    (hsurj : ∀ {s : Set (Fin n)} (hs : IsProper s) (x : (X.obj s).carrier),
      ∃ y, k.onFace hs y = q.onFace hs x) :
    ∃ d : BoundaryMap K X Y, ∀ {s : Set (Fin n)} (hs : IsProper s) (x : (X.obj s).carrier),
      k.onFace hs (d.onFace hs x) = q.onFace hs x := by
  refine ⟨{
    onFace := fun {s} hs => factorEmbedding (q.onFace hs) (k.onFace hs) (hsurj hs)
    onFace_strong := fun {s} hs =>
      strong_factorEmbedding _ _ (q.onFace_strong hs) (k.onFace_strong hs) _
    compat := ?_ }, fun hs x => factorEmbedding_apply _ _ _ x⟩
  intro s t hs ht hst
  ext x
  apply (k.onFace ht).injective
  have h1 := DFunLike.congr_fun (q.compat hs ht hst) x
  have h2 := DFunLike.congr_fun (k.compat hs ht hst)
    (factorEmbedding (q.onFace hs) (k.onFace hs) (hsurj hs) x)
  simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
  rw [factorEmbedding_apply, h1, h2, factorEmbedding_apply]

/-- Every proper face of the one-axis cube is its base face. -/
theorem IsProper.fin_one_eq_empty {s : Set (Fin 1)} (hs : IsProper s) : s = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Set.ne_empty_iff_nonempty.mp hne
  apply hs
  ext j
  constructor
  · intro _
    simp
  · intro _
    have hji : j = i := Subsingleton.elim _ _
    rw [hji]
    exact hi

/-- The empty face is proper in dimension one. -/
theorem IsProper.empty_fin_one : IsProper (∅ : Set (Fin 1)) := by
  intro heq
  have hmem : (0 : Fin 1) ∈ (∅ : Set (Fin 1)) := by
    rw [heq]
    simp
  exact hmem

/-- In dimension one, a tagged boundary element is canonically its base-face element. -/
noncomputable def BoundaryElt.finOneEquiv {K : AbstractElementaryClass.{u}}
    (J : FaceFamily K 1) : BoundaryElt J ≃ (J.obj ∅).carrier where
  toFun b := (IsProper.fin_one_eq_empty b.1.property) ▸ b.2
  invFun x := ⟨⟨∅, IsProper.empty_fin_one⟩, x⟩
  left_inv b := by
    rcases b with ⟨⟨s, hs⟩, x⟩
    have hface := IsProper.fin_one_eq_empty hs
    subst s
    rfl
  right_inv _ := rfl

/-- In dimension zero there are no proper faces, hence no boundary occurrences. -/
theorem boundaryElt_isEmpty_fin_zero {K : AbstractElementaryClass.{u}}
    (J : FaceFamily K 0) : IsEmpty (BoundaryElt J) := by
  refine ⟨?_⟩
  rintro ⟨⟨s, hs⟩, x⟩
  apply hs
  ext i
  exact Fin.elim0 i

end
end AEC
