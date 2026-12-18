/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionMarks

/-! # Deletion prescription -/

@[expose] public section

namespace AEC
universe u
open FirstOrder Cardinal

namespace SchemeProjection

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} {P : SchemeProjection C D}
  {p : StationaryPrescription K _ C} {q : StationaryPrescription K _ D}
  {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}

/-- Read both identifications in a prescription lift on the same named positions. -/
theorem LiftsPrescription.onPositions (lift : P.LiftsPrescription p q) (X : C.Object μ hμ)
    {I : Type u} (b : Fin q.n ≃ I) :
    ∃ (t : P.RetainedOver hμ X) (e : t.idx ≃ I), t.ν = μ ∧
      SameGaloisType t.toFull (p.assign hμ X) e (((p.arity _ X).trans (finCongr
        lift.choose)).trans b) ∧
      SameGaloisType t.toProj (q.assign _ (P.obj X)) e ((q.arity _ _).trans b) := by
  obtain ⟨t, k, ht, src, tgt⟩ := lift.choose_spec μ hμ X
  refine ⟨t, (k.trans (finCongr lift.choose)).trans b, ht, ?_, ?_⟩
  · refine infra_79s_sameGalois_reindex src (((p.arity _ X).trans (finCongr lift.choose)).trans b)
      _ _ ?_ (fun _ => rfl)
    intro j
    change k.symm _ = k.symm ((p.arity _ X) ((p.arity _ X).symm _))
    rw [Equiv.apply_symm_apply]
  · refine infra_79s_sameGalois_reindex tgt ((q.arity _ _).trans b) _ _ ?_ (fun _ => rfl)
    intro j
    change (k.trans (finCongr lift.choose)).symm _ =
      (k.trans (finCongr lift.choose)).symm ((q.arity _ _) ((q.arity _ _).symm _))
    rw [Equiv.apply_symm_apply]

/-- Apply exact type correspondence with a common position type, not necessarily either
representative's own index type. -/
theorem ReflectsTypesAt.aligned (reflects : P.ReflectsTypesAt μ) (t z : P.RetainedOver hμ X)
    {I : Type u} (e : t.idx ≃ I) (d : z.idx ≃ I) (ht : t.ν = μ) (hz : z.ν = μ) (hi : #I < μ)
    (same : SameGaloisType t.toProj z.toProj e d) : SameGaloisType t.toFull z.toFull e d := by
  have h := reflects hμ X t z (e.trans d.symm) ht hz ((mk_congr d).trans_lt hi)
    (infra_79s_sameGalois_reindex same d.symm _ _ (fun _ => rfl) (fun _ =>
      (d.symm_apply_apply _).symm))
  exact infra_79s_sameGalois_reindex h d _ _ (fun j => congrArg e.symm (d.apply_symm_apply j).symm)
    (fun _ => rfl)

theorem LiftsPrescription.realization_iff (lift : P.LiftsPrescription p q) (cmp : P.Comparison)
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D) (ac : General.AmalgamationAt C hμ)
    (ad : General.AmalgamationAt D (P.levels hμ)) (reflects : P.ReflectsTypesAt μ)
    (t : P.RetainedOver hμ X) (ht : t.ν = μ) {I : Type u} (e : t.idx ≃ I) (b : Fin q.n ≃ I) :
    SameGaloisType t.toFull (p.assign hμ X) e (((p.arity _ X).trans (finCongr lift.choose)).trans
      b) ↔
      SameGaloisType t.toProj (q.assign _ (P.obj X)) e ((q.arity _ _).trans b) := by
  obtain ⟨z, d, hz, src, tgt⟩ := lift.onPositions X b
  constructor
  · intro h
    have mid := infra_79s_trans_at hC ac (p.assign_level _ _) ht.le hz.le h src.symm
    exact infra_79s_trans_at hD ad hz ht.le (q.assign_level _ _).le
      (P.sameGaloisType_toProj cmp t z e d mid) tgt
  · intro h
    have mid := infra_79s_trans_at hD ad (q.assign_level _ _) ht.le hz.le h tgt.symm
    have : Finite I := Finite.of_equiv _ b
    exact infra_79s_trans_at hC ac hz ht.le (p.assign_level _ _).le
      (reflects.aligned t z e d ht hz ((lt_aleph0_of_finite I).trans_le (C.eligible_infinite μ
        hμ)) mid) src

end SchemeProjection

namespace CubeScheme.DeletionSquare

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {D : CubeScheme K n}
  {C : CubeScheme K (n + 1)} {E : CubeScheme K (n + 2)}
  {p : StationaryPrescription K _ C.W} {q : StationaryPrescription K _ D.W} {L : Type u}
  {kd : MarkKinds C (L ⊕ ULift.{u} ℕ)} {kd' : MarkKinds D (L ⊕ ULift.{u} ℕ)} {i : Fin (n + 1)}
  {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
  {P : AxisDeletion C D i p q kd kd'} {lo : Increment D C q} {up : Increment C E p}
  {it : IteratedIncrement W r (n + 1) C p} (G : DeletionSquare P lo up it)

private theorem lower_square {μ ν : Cardinal.{u}} {hμ : μ ∈ E.W.eligible} {hν : ν ∈ E.W.eligible}
    {A : E.W.Object μ hμ} {B : E.W.Object ν hν}
    (f : SystemArrow K _ (E.W.asSystem hμ A) (E.W.asSystem hν B)) (hf : E.W.permitted A B f) :
    (P.arr _ _ (up.lower.arr _ _ f hf) (up.lower.arr_permitted _ _ f hf)).comp (G.cover B).iso.onX =
      (G.cover A).iso.onX.comp (lo.lower.arr _ _ (G.arrow A B f hf)
        (G.arrow_permitted A B f hf)) := by
  let a := ((up.arrows A B f).mp hf).choose
  have eq : up.lower.arr A B f hf = a.onX := by
    apply SystemArrow.ext
    intro v
    ext y
    obtain ⟨x, rfl⟩ := (up.lower.iso A v).surjective y
    exact (up.lower.arr_comm A B f hf v x).trans (((up.arrows A B f).mp hf).choose_spec.2.1 v
      x).symm
  let c := (G.cover A).conjugate (G.cover B) (G.pairArrow A B f hf)
  have eq' : lo.lower.arr _ _ (G.arrow A B f hf) (G.arrow_permitted A B f hf) = c.onX := by
    apply SystemArrow.ext
    intro v
    ext y
    obtain ⟨x, rfl⟩ := (lo.lower.iso (G.cover A).obj v).surjective y
    exact (lo.lower.arr_comm _ _ _ _ v x).trans (lo.glue_lower _ (lo.verticalComm_of_markedArrow
      c) v x)
  have pe : P.arr _ _ (up.lower.arr _ _ f hf) (up.lower.arr_permitted _ _ f hf) =
      P.arr _ _ a.onX a.onX_arrow := by congr 1
  erw [pe, eq']
  apply SystemArrow.ext
  intro v
  ext x
  exact congrArg (fun z => (G.cover B).iso.onX.onVertex v ((P.arr _ _ a.onX a.onX_arrow).onVertex
    v z))
    (infra_79s_invArrow_left (G.cover A).iso.onX (G.cover A).bijX v x).symm

/-- The two routes to the projected lower layer agree up to the cover isomorphism, both on
the parameter object and on the actual tuple host. Exact correspondence there identifies
the prescription on the entire projected cube. -/
theorem lifts {s : StationaryPrescription K _ E.W}
    (liftUp : up.lower.toSchemeProjection.LiftsPrescription s p)
    (liftLo : lo.lower.toSchemeProjection.LiftsPrescription p q)
    (isoQ : q.CommutesWithIso)
    (rp : ∀ μ ∈ E.W.eligible, P.toSchemeProjection.ReflectsTypesAt μ)
    (rl : ∀ μ ∈ E.W.eligible, lo.lower.toSchemeProjection.ReflectsTypesAt μ) :
    G.projection.LiftsPrescription s p := by
  let pos : Fin q.n ≃ ULift.{u} (Fin q.n) := Equiv.ulift.symm
  let k := (finCongr P.lifts.choose).trans pos
  refine ⟨liftUp.choose, ?_⟩
  intro μ hμ A
  obtain ⟨t, e, ht, src, mid⟩ := liftUp.onPositions A k
  let B := t.host
  let root : (cubeShape.{u} n).Vertex := ⟨∅⟩
  have hv (j : t.idx) : (t.toProj.val j).1 = P.vmap root := by
    have v := sameGaloisType_vertex _ _ mid (e j)
    erw [e.symm_apply_apply] at v
    have h := it.assignment_vertex_empty _ _ (up.lower.obj A) (k.symm (e j))
    exact v.trans (h.trans (ULift.ext (by rw [P.face, Set.image_empty]) : P.vmap root = ⟨∅⟩).symm)
  let v : P.toSchemeProjection.Retained (up.lower.obj B) t.idx := fun j =>
    ⟨root, cast (congrArg (fun w => ((C.W.asSystem _ (up.lower.obj B)).obj w).carrier) (hv j))
      (t.toProj.val j).2⟩
  let a : P.toSchemeProjection.RetainedOver _ (up.lower.obj A) :=
    ⟨t.ν, _, up.lower.obj B, t.toProj.incl, t.toProj.incl_arrow, t.idx, v⟩
  have va : P.toSchemeProjection.full v = t.toProj.val :=
    funext fun j => Sigma.ext (hv j).symm (cast_heq _ _)
  have ma : SameGaloisType a.toFull (p.assign _ (up.lower.obj A)) e
      (((p.arity _ _).trans (finCongr P.lifts.choose)).trans pos) := by
    obtain ⟨ρ, hρ, Z, f, g, hf, hg, sq, vals⟩ := mid
    refine ⟨ρ, hρ, Z, f, g, hf, hg, sq, fun j => ?_⟩
    exact (congrArg f.mapOcc (congrFun va _)).trans (vals j)
  let level := G.ready hμ
  have pa := (P.lifts.realization_iff P.comparison G.src G.tgt level.sourceAmalg level.targetAmalg
    (rp μ hμ) a ht e pos).mp ma
  let o := P.toSchemeProjection.proj v
  let bs := (G.cover B).iso.onX
  let as_ := (G.cover A).iso.onX
  let vals := fun j => bs.mapOcc (o j)
  let f := G.arrow A B t.incl t.incl_arrow
  have hf := G.arrow_permitted A B t.incl t.incl_arrow
  let b : lo.lower.toSchemeProjection.RetainedOver _ (G.cover A).obj :=
    ⟨t.ν, _, (G.cover B).obj, f, hf, t.idx, lo.lower.toSchemeProjection.unproj vals⟩
  have vb : b.toProj.val = vals := lo.lower.toSchemeProjection.proj_unproj vals
  have ar := (G.cover A).iso.onX_arrow
  have comp : SameGaloisType a.toProj (b.toProj.restrict as_ ar) e e := by
    refine ⟨t.ν, _, lo.lower.obj (G.cover B).obj, bs, SystemArrow.refl _, (G.cover B).iso.onX_arrow,
      D.W.structural_iso _ _ _ (D.W.isStructIso_refl _), fun w => ?_, fun j => ?_⟩
    · exact congrArg (fun F => F.onVertex w) (G.lower_square t.incl t.incl_arrow)
    · exact (congrFun vb _).symm
  let hQ := isoQ _ _ as_ ar (G.cover A).bijX
  let l := q.arity _ (P.obj (up.lower.obj A))
  let zpos := q.arity _ (lo.lower.obj (G.cover A).obj)
  have cert := infra_79s_sameGalois_reindex hQ (zpos.trans pos) (l.trans pos) (zpos.trans pos)
    (fun j => congrArg l.symm (zpos.apply_symm_apply (pos.symm j)).symm) (fun _ => rfl)
  have via := infra_79s_trans_at G.tgt level.targetAmalg ht (r1 :=
    a.toProj) ht.le (q.assign_level _ _).le comp.symm pa
  have H := infra_79s_trans_at G.tgt level.targetAmalg
    (r2 := (q.assign _ (lo.lower.obj (G.cover A).obj)).restrict as_ ar)
    (q.assign_level _ _) ht.le (q.assign_level _ (lo.lower.obj (G.cover A).obj)).le via cert
  have mb : SameGaloisType b.toProj (q.assign _ (lo.lower.obj (G.cover A).obj)) e
      ((q.arity _ _).trans pos) := by
    obtain ⟨ρ, hρ, Z, f₁, f₂, h₁, h₂, sq, vals⟩ := H
    refine ⟨ρ, hρ, Z, f₁, f₂, h₁, h₂, fun w => ?_, vals⟩
    ext y
    obtain ⟨x, rfl⟩ := ((G.cover A).bijX w).surjective y
    exact DFunLike.congr_fun (sq w) x
  have full := (liftLo.realization_iff lo.lower_comparison G.src G.tgt level.sourceAmalg
    level.targetAmalg
    (rl μ hμ) b ht e pos).mpr mb
  let z := fun j => lo.lower.pullOcc (G.cover B).obj (vals j)
  let m : G.projection.RetainedOver hμ A :=
    ⟨t.ν, t.hν, B, t.incl, t.incl_arrow, t.idx, G.projection.unproj z⟩
  have vfull (j : t.idx) : m.toFull.val j = t.toFull.val j := by
    change G.back B (lo.lower.pullOcc (G.cover B).obj (vals j)) = _
    refine (G.back_layer B false (o j)).trans ?_
    have H : (⟨P.vmap (o j).1, (P.iso _ (o j).1).symm (o j).2⟩ : Occurrence K _ _) =
      t.toProj.val j := by
      refine Eq.trans ?_ (congrFun va j)
      exact congrArg (Sigma.mk (P.vmap (v j).1)) ((P.iso (up.lower.obj B)
        (v j).1).symm_apply_apply _)
    exact (congrArg (up.lower.pullOcc B) H).trans
      (congrArg (Sigma.mk _) ((up.lower.iso B _).symm_apply_apply _))
  have vproj : m.toProj.val = b.toFull.val := G.projection.proj_unproj z
  let d := e.trans (k.symm.trans (finCongr liftUp.choose).symm)
  let srcPos := ((s.arity hμ A).trans (finCongr liftUp.choose)).trans k
  let tgtPos := (p.arity _ (G.cover A).obj).trans k
  have src' : SameGaloisType m.toFull (s.assign hμ A) e srcPos := by
    obtain ⟨ρ, hρ, Z, f₁, f₂, h₁, h₂, sq, vals⟩ := src
    refine ⟨ρ, hρ, Z, f₁, f₂, h₁, h₂, sq, fun j => ?_⟩
    exact (congrArg f₁.mapOcc (vfull _)).trans (vals j)
  have tgt' : SameGaloisType m.toProj (p.assign _ (G.cover A).obj) e tgtPos := by
    obtain ⟨ρ, hρ, Z, f₁, f₂, h₁, h₂, sq, vals⟩ := full
    refine ⟨ρ, hρ, Z, f₁, f₂, h₁, h₂, sq, fun j => ?_⟩
    exact (congrArg f₁.mapOcc (congrFun vproj _)).trans (vals j)
  refine ⟨m, d, ht, infra_79s_sameGalois_reindex src' srcPos.symm _ _ (fun _ => rfl)
    (fun j => (srcPos.symm_apply_apply j).symm), ?_⟩
  refine infra_79s_sameGalois_reindex tgt' tgtPos.symm _ _ ?_ (fun j =>
    (tgtPos.symm_apply_apply j).symm)
  intro j
  let x := p.arity _ (G.cover A).obj j
  exact congrArg (fun y => e.symm (k y)) ((finCongr liftUp.choose).apply_symm_apply x)

end CubeScheme.DeletionSquare
end AEC
