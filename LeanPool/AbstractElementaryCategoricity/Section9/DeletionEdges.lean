/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionSquare

/-! # Deletion edges -/

@[expose] public section

namespace AEC.CubeScheme.DeletionSquare

universe u
open FirstOrder

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {D : CubeScheme K n}
  {C : CubeScheme K (n + 1)} {E : CubeScheme K (n + 2)}
  {p : StationaryPrescription K _ C.W} {q : StationaryPrescription K _ D.W}
  {κ : Type u} {kd : MarkKinds C κ} {kd' : MarkKinds D κ} {i : Fin (n + 1)}
  {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
  {P : AxisDeletion C D i p q kd kd'} {lo : Increment D C q} {up : Increment C E p}
  {it : IteratedIncrement W r (n + 1) C p} (G : DeletionSquare P lo up it)
  {μ : Cardinal.{u}} {hμ : μ ∈ E.W.eligible} (A : E.W.Object μ hμ)

private def Edge {s t : (cubeShape.{u} (n + 1)).Vertex} (h : s.down ⊆ t.down)
    (a : G.Chart s) (b : G.Chart t) : Prop :=
  ∀ (hs : a.vertex.down ⊆ b.vertex.down) (x),
    b.iso A ((E.faces hμ A).incl hs x) = (C.faces _ (G.cover A).obj).incl h (a.iso A x)

private theorem leg_edge (b : Bool) {s t : (cubeShape.{u} n).Vertex} (h : s.down ⊆ t.down) (x) :
    G.leg A b t ((D.faces _ (P.obj ((up.layer b).obj A))).incl h x) =
      (D.faces _ ((lo.layer b).obj (G.cover A).obj)).incl h (G.leg A b s x) := by
  cases b
  · exact DFunLike.congr_fun ((G.cover A).iso.onX.comm (i := s) (j := t) h) x
  · exact DFunLike.congr_fun ((G.cover A).iso.onY.comm (i := s) (j := t) h) x

private theorem horizontal (b : Bool) (s t : (cubeShape.{u} n).Vertex)
    (h : ((lo.layer b).vmap s).down ⊆ ((lo.layer b).vmap t).down) :
    G.Edge A h (G.layerChart b s) (G.layerChart b t) := by
  intro hs x
  have hst := lo.layer_subset h
  have hP := P.vmap_mono hst
  let a := (up.layer b).iso A (P.vmap s) x
  let y := P.iso ((up.layer b).obj A) s a
  let z := G.leg A b s y
  let L := lo.layer b
  let B := (G.cover A).obj
  apply (L.iso B t).injective
  have src := (up.layer b).edge A hP x
  have mid := P.edge ((up.layer b).obj A) hst a
  have leg := G.leg_edge A b hst y
  have tgt := L.edge B hst ((L.iso B s).symm z)
  exact ((L.iso B t).apply_symm_apply _).trans
    ((congrArg (fun w => G.leg A b t (P.iso ((up.layer b).obj A) t w)) src).trans
      ((congrArg (G.leg A b t) mid).trans (leg.trans
        (((congrArg ((D.faces _ (L.obj B)).incl hst) ((L.iso B s).apply_symm_apply
          z)).symm).trans tgt.symm))))

private theorem vertical (s : (cubeShape.{u} n).Vertex)
    (h : (lo.lower.vmap s).down ⊆ (lo.upper.vmap s).down) :
    G.Edge A h (G.layerChart false s) (G.layerChart true s) := by
  intro hs x
  let B := (G.cover A).obj
  let a := up.lower.iso A (P.vmap s) x
  let y := P.iso (up.lower.obj A) s a
  let z := G.leg A false s y
  apply (lo.upper.iso B s).injective
  have src := (up.axis A).vertical (P.vmap s).down x
  have mid := P.arr_comm _ _ (up.axis A).incl (up.axis A).permitted s a
  have leg := DFunLike.congr_fun (congrArg (fun f => f.onVertex s) (G.cover A).iso.comm) y
  have tgt := (lo.axis B).vertical s.down ((lo.lower.iso B s).symm z)
  exact ((lo.upper.iso B s).apply_symm_apply _).trans
    ((congrArg (fun w => G.leg A true s (P.iso (up.upper.obj A) s w)) src).trans
      ((congrArg (G.leg A true s) mid.symm).trans (leg.trans
        (((congrArg ((lo.axis B).incl.onVertex s) ((lo.lower.iso B s).apply_symm_apply
          z)).symm).trans tgt.symm))))

theorem edge {s t : Set (Fin (n + 1))} (h : s ⊆ t) (x) :
    G.projection.iso A ⟨t⟩ ((E.faces hμ A).incl (show (G.projection.vmap ⟨s⟩).down ⊆
      (G.projection.vmap ⟨t⟩).down by rw [G.face, G.face]; exact Set.image_mono h) x) =
      (C.faces _ (G.cover A).obj).incl h (G.projection.iso A ⟨s⟩ x) := by
  suffices H : ∀ (v w : (cubeShape.{u} (n + 1)).Vertex) (h : v.down ⊆ w.down),
      G.Edge A h (G.chart v) (G.chart w) from H ⟨s⟩ ⟨t⟩ h _ x
  intro v w h
  obtain ⟨b, s, rfl⟩ := lo.exists_layer_vmap v
  obtain ⟨c, t, rfl⟩ := lo.exists_layer_vmap w
  rw [G.chart_layer, G.chart_layer]
  cases b <;> cases c
  · exact G.horizontal A false s t h
  · have st := lo.lower_subset_upper h
    have v₀ : (lo.lower.vmap s).down ⊆ (lo.upper.vmap s).down := by
      erw [lo.lower.face s.down, lo.upper.face s.down]; exact Set.subset_insert ..
    have h₀ : (lo.upper.vmap s).down ⊆ (lo.upper.vmap t).down := by
      erw [lo.upper.face s.down, lo.upper.face t.down]; exact Set.insert_subset_insert
        (Set.image_mono st)
    have v₁ : (up.lower.vmap (P.vmap s)).down ⊆ (up.upper.vmap (P.vmap s)).down := by
      erw [up.lower.face (P.vmap s).down, up.upper.face (P.vmap s).down]; exact Set.subset_insert ..
    have h₁ : (up.upper.vmap (P.vmap s)).down ⊆ (up.upper.vmap (P.vmap t)).down := by
      erw [up.upper.face (P.vmap s).down, up.upper.face (P.vmap t).down]
      exact Set.insert_subset_insert (Set.image_mono (P.vmap_mono st))
    intro _ x
    exact (congrArg (G.layerIso A true t) (DFunLike.congr_fun (E.edge_trans hμ A v₁ h₁) x)).trans
      ((G.horizontal A true s t h₀ h₁ _).trans
        ((congrArg ((C.faces _ (G.cover A).obj).incl h₀) (G.vertical A s v₀ v₁ x)).trans
          (DFunLike.congr_fun (C.edge_trans _ (G.cover A).obj v₀ h₀) _).symm))
  · exact (lo.not_upper_subset_lower h).elim
  · exact G.horizontal A true s t h

end AEC.CubeScheme.DeletionSquare
