/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionPointed
import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionComparison

/-! # Deletion comparison -/

@[expose] public section

namespace AEC.CubeScheme.DeletionSquare

universe u
open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {D : CubeScheme K n}
  {C : CubeScheme K (n + 1)} {E : CubeScheme K (n + 2)}
  {p : StationaryPrescription K _ C.W} {q : StationaryPrescription K _ D.W} {L : Type u}
  {kd : MarkKinds C (L ⊕ ULift.{u} ℕ)} {kd' : MarkKinds D (L ⊕ ULift.{u} ℕ)} {i : Fin (n + 1)}
  {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
  {P : AxisDeletion C D i p q kd kd'} {lo : Increment D C q} {up : Increment C E p}
  {it : IteratedIncrement W r (n + 1) C p} (G : DeletionSquare P lo up it)
  {μ : Cardinal.{u}} {hμ : μ ∈ E.W.eligible} (A B : E.W.Object μ hμ)

private noncomputable def entry (b : Bool)
    (o : Occurrence K _ (D.W.asSystem _ (P.obj ((up.layer b).obj A)))) :=
  (lo.layer b).pullOcc (G.cover A).obj ⟨o.1, G.leg A b o.1 o.2⟩

private theorem entry_cases (x : Occurrence K _ (C.W.asSystem _ (G.cover A).obj)) :
    ∃ b o, G.entry A b o = x := by
  have leg (b : Bool) (o : Occurrence K _ (D.W.asSystem _ ((lo.layer b).obj (G.cover A).obj))) :
      ∃ z, G.entry A b z = (lo.layer b).pullOcc (G.cover A).obj o := by
    obtain ⟨v,y⟩ := o
    exact ⟨⟨v, (G.leg A b v).symm y⟩, congrArg ((lo.layer b).pullOcc (G.cover A).obj)
      (congrArg (Sigma.mk v) ((G.leg A b v).apply_symm_apply y))⟩
  rcases lo.pullOcc_cases (G.cover A).obj x with ⟨o, rfl⟩ | ⟨o, rfl⟩
  · exact ⟨false, leg false o⟩
  · exact ⟨true, leg true o⟩

/-- Read a permitted arrow of the covers as a positional arrow of the projected pairs,
keeping its action on occurrences in each layer. -/
private theorem uncover (F : SystemArrow K _ (C.W.asSystem _ (G.cover A).obj)
    (C.W.asSystem _ (G.cover B).obj))
    (hF : C.W.permitted (G.cover A).obj (G.cover B).obj F) :
    ∃ d : MarkedArrow K _ D.W q (G.pair A) (G.pair B),
      d.markMap = (p.arity _ (up.lower.obj A)).trans (p.arity _ (up.lower.obj B)).symm ∧
      (∀ o, F.mapOcc (G.entry A false o) = G.entry B false (d.onX.mapOcc o)) ∧
      ∀ o, F.mapOcc (G.entry A true o) = G.entry B true (d.onY.mapOcc o) := by
  obtain ⟨k, kp, kx, ky⟩ := (lo.arrows _ _ F).mp hF
  let a := G.cover A
  let b := G.cover B
  let d := infra82MarkedCompGeneral a.iso (infra82MarkedCompGeneral k (b.iso.inverse b.bijX
    b.bijY))
  refine ⟨d, ?_, ?_, ?_⟩
  · ext j
    apply (p.arity _ (up.lower.obj B)).injective
    apply Fin.ext
    have eq : b.iso.markMap (d.markMap j) = k.markMap (a.iso.markMap j) :=
      b.iso.markMap.apply_symm_apply _
    have pos := G.axis_pos B (d.markMap j)
    change (q.arity _ (lo.lower.obj b.obj) (b.iso.markMap (d.markMap j))).val = _ at pos
    rw [eq, kp] at pos
    let s := q.arity _ (lo.lower.obj a.obj)
    let t := q.arity _ (lo.lower.obj b.obj)
    change (t (t.symm (s (a.iso.markMap j)))).val = _ at pos
    rw [t.apply_symm_apply] at pos
    let v := p.arity _ (up.lower.obj B)
    change _ = (v (v.symm (p.arity _ (up.lower.obj A) j))).val
    rw [v.apply_symm_apply]
    exact pos.symm.trans (G.axis_pos A j)
  · intro o
    refine (lo.lower.mapOcc_pullOcc F k.onX kx _).trans (congrArg (lo.lower.pullOcc b.obj) ?_)
    exact congrArg (Sigma.mk o.1) (infra_79s_invArrow_right b.iso.onX b.bijX o.1 _).symm
  · intro o
    refine (lo.upper.mapOcc_pullOcc F k.onY ky _).trans (congrArg (lo.upper.pullOcc b.obj) ?_)
    exact congrArg (Sigma.mk o.1) (infra_79s_invArrow_right b.iso.onY b.bijY o.1 _).symm

theorem sameLevel (pointed : PointedAt p μ) (reflects : P.toSchemeProjection.ReflectsTypesAt μ)
    {α : Type u} (xs : G.projection.Retained A α) (ys : G.projection.Retained B α) (hb : #α < μ)
    (hd : C.W.DiagramEq (G.projection.obj A) (G.projection.obj B) (G.projection.proj xs)
      (G.projection.proj ys)) :
    E.W.DiagramEq A B (G.projection.full xs) (G.projection.full ys) := by
  classical
  obtain ⟨F, hi, hm⟩ := (C.W.diagram_iso _ _ _ _ hb).mp hd
  obtain ⟨d, pos, dx, dy⟩ := G.uncover A B F (C.W.structural_iso _ _ _ hi)
  let J (b : Bool) := { j : α // ∃ o, G.entry A b o = G.projection.proj xs j }
  let z (b : Bool) (j : J b) := j.property.choose
  have hz (b : Bool) (j : J b) : G.entry A b (z b j) = G.projection.proj xs j :=
    j.property.choose_spec
  have bound (b : Bool) : #(J b) < μ := (Cardinal.mk_subtype_le _).trans_lt hb
  obtain ⟨a, ap, _, _, mx, my⟩ := G.lift_pair_lists A B pointed reflects d pos
    (z false) (z true) (bound false) (bound true)
  let vert := up.verticalComm_of_markedArrow a
  let f := up.glue _ vert
  have hf := up.glue_permitted a (ap.trans pos) vert
  have back {X : E.W.Object μ hμ} (t : G.projection.Retained X α) (j : α) :
      G.back X (G.projection.proj t j) = G.projection.full t j :=
    congrArg (Sigma.mk _) ((G.projection.iso X _).symm_apply_apply _)
  have matchEntry (j : α) : f.mapOcc (G.projection.full xs j) = G.projection.full ys j := by
    obtain ⟨b, o, ho⟩ := G.entry_cases A (G.projection.proj xs j)
    let t : J b := ⟨j, o, ho⟩
    have src := (congrArg (G.back A) (hz b t)).trans (back xs j)
    have dst := (congrArg (G.back B) ((congrArg F.mapOcc (hz b t)).trans (hm j).symm)).trans
      (back ys j)
    refine (congrArg f.mapOcc src).symm.trans (Eq.trans ?_ dst)
    cases b
    · erw [dx, G.back_layer, G.back_layer, up.lower.mapOcc_pullOcc f a.onX
        (fun v x => (up.glue_lower _ vert v x).symm)]
      exact congrArg (up.lower.pullOcc B) (mx t)
    · erw [dy, G.back_layer, G.back_layer, up.upper.mapOcc_pullOcc f a.onY
        (fun v x => (up.glue_upper _ vert v x).symm)]
      exact congrArg (up.upper.pullOcc B) (my t)
  exact (congrArg (E.W.DiagramEq A B (G.projection.full xs)) (funext matchEntry)).mp
    (E.W.diagram_preserved A B f hf _ hb hb)

theorem comparison (m : E.IsMarked) (pt : ∀ μ ∈ E.W.eligible, PointedAt p μ)
    (rt : ∀ μ ∈ E.W.eligible, P.toSchemeProjection.ReflectsTypesAt μ) : G.projection.Comparison
      := by
  apply G.projection.comparison_of_sameLevel m.package
  · rintro ⟨s⟩ ⟨t⟩ eq
    apply ULift.ext
    have h := congrArg ULift.down eq
    rw [G.face, G.face] at h
    exact (Set.image_injective.mpr (Fin.succAbove_right_injective)).eq_iff.mp h
  · intro μ hμ A B α xs ys hb hd
    exact G.sameLevel A B (pt μ hμ) (rt μ hμ) xs ys hb hd

end AEC.CubeScheme.DeletionSquare
