/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout

/-!
# Lemma 9.5 (joint form) in dimension one

aec.tex, "Proof of Lemma 9.5 and Theorem 9.6": "For `n = 1`, its only proper projection is its
base. Theorem 9.3 identifies the full-scheme diagrams on that base with its projected diagrams.
The given base arrow preserves the latter, proving the assertion."

In Lean: for `C_1` produced by `CubeScheme.IteratedIncrement`, every boundary element lies in the
lower layer (the base). The increment's `lower_comparison` identifies `C_1`-diagrams of retained
lists with `C_0`-diagrams of their projections; the boundary map induces a full arrow of `C_0`
(`CubeScheme.Layer.lowerSystemArrow`), which is permitted because the boundary map preserves
the marks of the base, including any named data of the root (`Increment.lower_permitted`), and
permitted arrows preserve bounded diagrams (`WorkingScheme.diagram_preserved`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Move a tagged boundary element along an equality of faces. -/
theorem CubeScheme.boundaryOcc_transport {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {J Kf : C.W.Object μ hμ}
    (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf)) {s t : Set (Fin n)} (hst : s = t)
    (hs : IsProper s) (ht : IsProper t) (x : ((C.faces hμ J).obj s).carrier) :
    ∃ y : ((C.faces hμ J).obj t).carrier, C.boundaryOcc J s x = C.boundaryOcc J t y ∧
      C.boundaryOcc Kf s (h.onFace hs x) = C.boundaryOcc Kf t (h.onFace ht y) := by
  subst hst
  exact ⟨x, rfl, rfl⟩

/-- **Lemma 9.5 (joint form) for `n = 1`**, at every eligible level of the iterated
construction and for every boundary map. -/
theorem infra_9_5_joint_one (K : AbstractElementaryClass.{u}) (D : CubeScheme K 1)
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {q : StationaryPrescription K _ D.W} (hIter : CubeScheme.IteratedIncrement W r 1 D q) :
    ∀ μ (hμ : μ ∈ D.W.eligible) (J Kf : D.W.Object μ hμ)
      (h : BoundaryMap K (D.faces _ J) (D.faces _ Kf)), h.PreservesMarks D →
      ∀ {α : Type u} (xs : α → BoundaryElt (D.faces _ J)), #α < μ →
        D.W.DiagramEq (X := J) (Y := Kf)
          (fun i => D.boundaryOcc J (xs i).1.val (xs i).2)
          (fun i => D.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2)) := by
  intro μ hμ J Kf h hm α xs hα
  cases hIter with
  | succ prev working step lift iso =>
  cases prev with
  | zero root _ _ =>
  let L := step.lower
  let v0 : (cubeShape.{u} 0).Vertex := ⟨∅⟩
  have hw0 : (L.vmap v0).down = ∅ := by
    rw [L.face]
    simp [CubeScheme.layerFace]
  have hw : IsProper (L.vmap v0).down := by
    rw [hw0]
    exact fun heq => Set.empty_ne_univ heq
  have hy : ∀ i, ∃ y : ((D.faces hμ J).obj (L.vmap v0).down).carrier,
      D.boundaryOcc J (xs i).1.val (xs i).2 = D.boundaryOcc J _ y ∧
      D.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2) =
        D.boundaryOcc Kf _ (h.onFace hw y) := fun i =>
    D.boundaryOcc_transport h ((IsProper.fin_one_eq_empty (xs i).1.property).trans hw0.symm)
      (xs i).1.property hw (xs i).2
  choose y hy1 hy2 using hy
  rw [show (fun i => D.boundaryOcc J (xs i).1.val (xs i).2) =
      fun i => D.boundaryOcc J _ (y i) from funext hy1,
    show (fun i => D.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2)) =
      fun i => D.boundaryOcc Kf _ (h.onFace hw (y i)) from funext hy2]
  let ys : L.toSchemeProjection.Retained J α := fun i => ⟨v0, y i⟩
  let ys' : L.toSchemeProjection.Retained Kf α := fun i => ⟨v0, h.onFace hw (y i)⟩
  change D.W.DiagramEq (X := J) (Y := Kf) (L.toSchemeProjection.full ys)
    (L.toSchemeProjection.full ys')
  refine (step.lower_comparison J Kf ys ys' hα hα).mpr ?_
  let g := CubeScheme.Layer.lowerSystemArrow (L := L) J Kf h
  have hg : _ := step.lower_permitted working h hm
  have hp := _root_.AEC.WorkingScheme.diagram_preserved _ (L.obj J) (L.obj Kf) g hg
    (L.toSchemeProjection.proj ys) hα hα
  have hproj : L.toSchemeProjection.proj ys' = fun i =>
      ⟨(L.toSchemeProjection.proj ys i).1,
        g.onVertex (L.toSchemeProjection.proj ys i).1 (L.toSchemeProjection.proj ys i).2⟩ := by
    funext i
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (L.iso Kf v0) (h.onFace hw (y i)) =
      (L.iso Kf v0) (h.onFace hw ((L.iso J v0).symm (L.iso J v0 (y i))))
    exact congrArg (fun z => L.iso Kf v0 (h.onFace hw z)) (Language.Equiv.symm_apply_apply _ _).symm
  rw [hproj]
  exact hp

end
end AEC
