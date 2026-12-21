/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.FaceFamily
public import LeanPool.AbstractElementaryCategoricity.Section5.SystemArrow

/-! # Boundary map -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A face is proper when it is not the full set of axes. For `n = 0` the only face is empty,
so the boundary is empty. -/
def IsProper {n : ℕ} (s : Set (Fin n)) : Prop :=
  s ≠ Set.univ

/-- The finite poset shape indexing all proper faces of an `n`-cube. -/
noncomputable def boundaryShape (n : ℕ) : SystemShape where
  Vertex := ULift.{u} {s : Set (Fin n) // IsProper s}
  vertexFinite := inferInstance
  specified s t := s.down.val ⊆ t.down.val

/-- Regard the proper faces and their specified inclusions as a system. -/
def FaceFamily.boundarySystem {K : AbstractElementaryClass.{u}} {n : ℕ}
    (F : FaceFamily K n) : SystemObject K (boundaryShape n) where
  obj s := F.obj s.down.val
  inK s := F.inK s.down.val
  edge h := F.incl h
  edge_strong h := F.incl_strong h

/-- **Definition 9.4.** The boundary `∂J` is the family of proper-axis projections, together with
their specified inclusions. A boundary map is a compatible family of arrows on those faces. -/
structure BoundaryMap (K : AbstractElementaryClass.{u}) {n : ℕ}
    (J Kf : FaceFamily K n) where
  /-- The embedding of each proper face into the corresponding face of the target family. -/
  onFace : ∀ {s : Set (Fin n)}, IsProper s →
    Language.Embedding K.τ (J.obj s).carrier (Kf.obj s).carrier
  onFace_strong : ∀ {s : Set (Fin n)} (hs : IsProper s), K.Strong (onFace hs)
  compat : ∀ {s t : Set (Fin n)} (hs : IsProper s) (ht : IsProper t) (hst : s ⊆ t),
    (onFace ht).comp (J.incl hst) = (Kf.incl hst).comp (onFace hs)

/-- Composition follows the `SystemArrow.comp` convention: first `f`, then `g`. -/
def BoundaryMap.comp {K : AbstractElementaryClass.{u}} {n : ℕ}
    {X Y Z : FaceFamily K n} (f : BoundaryMap K X Y) (g : BoundaryMap K Y Z) :
    BoundaryMap K X Z where
  onFace hs := (g.onFace hs).comp (f.onFace hs)
  onFace_strong hs := K.strong_trans _ _ (f.onFace_strong hs) (g.onFace_strong hs)
  compat hs ht hst := by
    ext x
    exact (congrArg (g.onFace ht) (DFunLike.congr_fun (f.compat hs ht hst) x)).trans
      (DFunLike.congr_fun (g.compat hs ht hst) (f.onFace hs x))

/-- A boundary map is a strong system arrow on the diagram of proper faces.

This packages compatibility only; it does not assert that the arrow is permitted by any
particular working scheme or that it preserves distinguished data. -/
def BoundaryMap.toSystemArrow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {J Kf : FaceFamily K n} (h : BoundaryMap K J Kf) :
    SystemArrow K (boundaryShape n) J.boundarySystem Kf.boundarySystem where
  onVertex s := h.onFace s.down.property
  onVertex_strong s := h.onFace_strong s.down.property
  comm := by
    intro s t hst
    exact h.compat s.down.property t.down.property hst

/-- A boundary isomorphism is a boundary map whose face maps are bijective. -/
def IsBoundaryIso {K : AbstractElementaryClass.{u}} {n : ℕ} {J Kf : FaceFamily K n}
    (h : BoundaryMap K J Kf) : Prop :=
  ∀ {s : Set (Fin n)} (hs : IsProper s), Function.Bijective (h.onFace hs)

end
end AEC
