/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionEdges

/-! # Deletion marks -/

@[expose] public section

namespace AEC.CubeScheme

universe u
open FirstOrder

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {D : CubeScheme K n}
  {C : CubeScheme K (n + 1)} {E : CubeScheme K (n + 2)}
  {p : StationaryPrescription K _ C.W} {q : StationaryPrescription K _ D.W} {L : Type u}

namespace Increment

variable (step : Increment D C q) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (A : C.W.Object μ hμ)

/-- The index of a higher-dimensional mark in the mark data of the specified layer. -/
def layerIdx : ∀ b : Bool, D.markData.idx ((step.layer b).obj A) → C.markData.idx A
  | false, j => (step.markIdx A).symm (.inl j)
  | true, j => (step.markIdx A).symm (.inr (.inl j))

theorem dat_layer (b : Bool) (j) : C.markData.dat A (step.layerIdx A b j) =
    (step.layer b).pullOcc A (D.markData.dat ((step.layer b).obj A) j) := by
  cases b
  · exact (step.mark_lower A j).1
  · exact (step.mark_upper A j).1

theorem kind_layer (kd : MarkKinds D (L ⊕ ULift.{u} ℕ)) (b : Bool) (j) :
    kindSucc step kd A (step.layerIdx A b j) = kd ((step.layer b).obj A) j := by
  cases b
  · exact kindSucc_lower step kd A j
  · exact kindSucc_upper step kd A j

end Increment

namespace DeletionSquare

variable {kd : MarkKinds C (L ⊕ ULift.{u} ℕ)} {kd' : MarkKinds D (L ⊕ ULift.{u} ℕ)}
    {i : Fin (n + 1)}
  {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
  {P : AxisDeletion C D i p q kd kd'} {lo : Increment D C q} {up : Increment C E p}
  {it : IteratedIncrement W r (n + 1) C p} (G : DeletionSquare P lo up it)
  {μ : Cardinal.{u}} {hμ : μ ∈ E.W.eligible} (A : E.W.Object μ hμ)

/-- Read a retained occurrence back in the upper-dimensional system. -/
noncomputable def back (o : Occurrence K _ (C.W.asSystem _ (G.cover A).obj)) :
    Occurrence K _ (E.W.asSystem hμ A) :=
  ⟨G.projection.vmap o.1, (G.projection.iso A o.1).symm o.2⟩

theorem back_layer (b : Bool)
    (o : Occurrence K _ (D.W.asSystem _ (P.obj ((up.layer b).obj A)))) :
    G.back A ((lo.layer b).pullOcc (G.cover A).obj ⟨o.1, G.leg A b o.1 o.2⟩) =
      (up.layer b).pullOcc A ⟨P.vmap o.1, (P.iso ((up.layer b).obj A) o.1).symm o.2⟩ := by
  obtain ⟨v,x⟩ := o
  let w := (lo.layer b).vmap v
  let y := ((lo.layer b).iso (G.cover A).obj v).symm (G.leg A b v x)
  change (⟨(G.chart w).vertex, ((G.chart w).iso A).symm y⟩ : Occurrence K _ _) = _
  dsimp only [w]
  rw [G.chart_layer]
  apply congrArg (Sigma.mk _)
  change ((up.layer b).iso A (P.vmap v)).symm ((P.iso _ v).symm
    ((G.leg A b v).symm (((lo.layer b).iso (G.cover A).obj v) y))) = _
  dsimp only [y]
  erw [Language.Equiv.apply_symm_apply, Language.Equiv.symm_apply_apply]

private theorem leg_marks (m : D.IsMarked) (b : Bool) :
    ∃ σ : D.markData.idx (P.obj ((up.layer b).obj A)) ≃
        D.markData.idx ((lo.layer b).obj (G.cover A).obj),
      ∀ j, D.markData.lab ((lo.layer b).obj (G.cover A).obj) (σ j) =
          D.markData.lab (P.obj ((up.layer b).obj A)) j ∧
        let o := D.markData.dat (P.obj ((up.layer b).obj A)) j
        (⟨o.1, G.leg A b o.1 o.2⟩ : Occurrence K _ _) =
          D.markData.dat ((lo.layer b).obj (G.cover A).obj) (σ j) := by
  cases b
  · exact ((m.arrows _ _ (G.cover A).iso.onX).mp (G.cover A).iso.onX_arrow).2
  · exact ((m.arrows _ _ (G.cover A).iso.onY).mp (G.cover A).iso.onY_arrow).2

theorem axis_pos (j : (up.axis A).pair.bIdx) :
    (q.arity _ (lo.lower.obj (G.cover A).obj) ((G.cover A).iso.markMap j)).val =
      (p.arity _ (up.lower.obj A) j).val := by
  rw [(G.cover A).pos]
  change ((q.arity _ _)
    ((q.arity _ _).symm ((q.arity _ _) (P.projectedPositions (up.axis A).pair j)))).val = _
  let e := q.arity _ (P.obj (up.lower.obj A))
  let f := q.arity _ (lo.lower.obj (G.cover A).obj)
  let z := finCongr P.lifts.choose (p.arity _ (up.lower.obj A) j)
  change (f (f.symm (e (e.symm z)))).val = _
  rw [f.apply_symm_apply, e.apply_symm_apply]
  rfl

private theorem back_axis (j : (up.axis A).pair.bIdx) :
    G.back A (lo.upper.pullOcc (G.cover A).obj ((lo.axis (G.cover A).obj).mark ((G.cover
      A).iso.markMap j))) =
      up.upper.pullOcc A ((up.axis A).mark j) := by
  let M := (up.axis A).pair
  let o := P.toSchemeProjection.proj (P.retainedMark it M) j
  have val := (G.cover A).iso.preserves_mark j
  change (⟨o.1, G.leg A true o.1 o.2⟩ : Occurrence K _ _) =
    (lo.axis (G.cover A).obj).mark ((G.cover A).iso.markMap j) at val
  rw [← val]
  refine (G.back_layer A true o).trans (congrArg (up.upper.pullOcc A) ?_)
  refine Eq.trans ?_ (congrFun (P.full_retainedMark it M) j)
  exact congrArg (Sigma.mk _) ((P.iso M.Y _).symm_apply_apply _)

theorem images (m : D.IsMarked) (labels : kd'.LabelDetermined)
    (j : C.markData.idx (G.cover A).obj) :
    ∃ d : E.markData.idx A, kindSucc up kd A d = kindSucc lo kd' (G.cover A).obj j ∧
      E.markData.dat A d = G.back A (C.markData.dat (G.cover A).obj j) := by
  have layer (b : Bool) (j : D.markData.idx ((lo.layer b).obj (G.cover A).obj)) :
      ∃ d, kindSucc up kd A d = kindSucc lo kd' (G.cover A).obj (lo.layerIdx _ b j) ∧
        E.markData.dat A d = G.back A (C.markData.dat (G.cover A).obj (lo.layerIdx _ b j)) := by
    obtain ⟨σ, matchMark⟩ := G.leg_marks A m b
    obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨d, kind, dat⟩ := P.images ((up.layer b).obj A) j
    refine ⟨up.layerIdx A b d, ?_, ?_⟩
    · rw [up.kind_layer, lo.kind_layer]
      exact kind.trans (labels _ _ _ _ (matchMark j).1.symm)
    · rw [up.dat_layer, lo.dat_layer, dat, ← (matchMark j).2]
      exact (G.back_layer A b _).symm
  obtain ⟨j, rfl⟩ := (lo.markIdx (G.cover A).obj).symm.surjective j
  rcases j with j | j | j
  · exact layer false j
  · exact layer true j
  · obtain ⟨j, rfl⟩ := (G.cover A).iso.markMap.surjective j
    refine ⟨(up.markIdx A).symm (.inr (.inr j)), ?_, ?_⟩
    · erw [kindSucc_axis, kindSucc_axis, G.axis_pos]
    · erw [(up.mark_axis A j).1, (lo.mark_axis _ _).1]
      exact (G.back_axis A j).symm

theorem retained (m : D.IsMarked) (labels : kd'.LabelDetermined) (d : E.markData.idx A)
    (hd : (E.markData.dat A d).1.down ⊆ Set.range i.castSucc.succAbove) :
    ∃ j : C.markData.idx (G.cover A).obj, kindSucc lo kd' (G.cover A).obj j = kindSucc up kd A d ∧
      G.projection.vmap (C.markData.dat (G.cover A).obj j).1 = (E.markData.dat A d).1 := by
  have layer (b : Bool) (d : C.markData.idx ((up.layer b).obj A))
      (hd : (E.markData.dat A (up.layerIdx A b d)).1.down ⊆ Set.range i.castSucc.succAbove) :
      ∃ j : C.markData.idx (G.cover A).obj,
        kindSucc lo kd' (G.cover A).obj j = kindSucc up kd A (up.layerIdx A b d) ∧
        G.projection.vmap (C.markData.dat (G.cover A).obj j).1 =
          (E.markData.dat A (up.layerIdx A b d)).1 := by
    let o := C.markData.dat ((up.layer b).obj A) d
    have hret : o.1.down ⊆ Set.range i.succAbove := by
      rw [up.dat_layer] at hd
      change ((up.layer b).vmap o.1).down ⊆ _ at hd
      rw [up.layer_vmap_down, Fin.range_succAbove] at hd
      rw [Fin.range_succAbove]
      intro k hk he
      have eq : k = i := he
      subst k
      apply hd (show i.castSucc ∈ layerFace b o.1.down by cases b <;> simp [layerFace, hk])
      rfl
    obtain ⟨j, kind, vert⟩ := P.retained ((up.layer b).obj A) d hret
    obtain ⟨σ, matchMark⟩ := G.leg_marks A m b
    refine ⟨lo.layerIdx _ b (σ j), ?_, ?_⟩
    · rw [lo.kind_layer, up.kind_layer]
      exact (labels _ _ _ _ (matchMark j).1).trans kind
    · rw [lo.dat_layer, up.dat_layer, ← (matchMark j).2]
      change (G.chart ((lo.layer b).vmap _)).vertex = (up.layer b).vmap o.1
      rw [G.chart_layer]
      exact congrArg (up.layer b).vmap vert
  obtain ⟨j, rfl⟩ := (up.markIdx A).symm.surjective d
  rcases j with j | j | j
  · exact layer false j hd
  · exact layer true j hd
  · refine ⟨(lo.markIdx _).symm (.inr (.inr ((G.cover A).iso.markMap j))), ?_, ?_⟩
    · erw [kindSucc_axis, kindSucc_axis, G.axis_pos]
    · erw [(lo.mark_axis _ _).1, (up.mark_axis A j).1]
      exact congrArg Sigma.fst (G.back_axis A j)

end DeletionSquare
end AEC.CubeScheme
