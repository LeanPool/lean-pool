/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.AxisDeletion
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Forward
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionIsolation
import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Restrict

/-! # Deletion pair -/

@[expose] public section

namespace AEC.CubeScheme.AxisDeletion

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {C : CubeScheme K (n + 1)}
  {D : CubeScheme K n} {i : Fin (n + 1)} {p : StationaryPrescription K _ C.W}
  {q : StationaryPrescription K _ D.W} {κ : Type u} {kd : MarkKinds C κ} {kd' : MarkKinds D κ}
  (P : AxisDeletion C D i p q kd kd') {W : WorkingScheme K oneVertexShape}
  {r : StationaryPrescription K _ W} (it : IteratedIncrement W r (n + 1) C p)
  (M : MarkedPair K _ C.W p)

include it in
theorem mark_vertex_root (j : M.bIdx) : (M.b j).1 = P.vmap ⟨∅⟩ := by
  have hv := sameGaloisType_vertex _ _ M.realizes (M.realEq j)
  change (M.b (M.realEq.symm (M.realEq j))).1 = ((p.assign _ M.X).val (M.realEq j)).1 at hv
  have hr := it.assignment_vertex_empty _ _ M.X ((p.arity _ M.X) (M.realEq j))
  have h : (M.b j).1 = (⟨∅⟩ : (cubeShape (n + 1)).Vertex) := by
    simpa using hv.trans (by simpa using hr : ((p.assign _ M.X).val (M.realEq j)).1 = ⟨∅⟩)
  exact h.trans (ULift.ext (by rw [P.face, Set.image_empty]) : P.vmap ⟨∅⟩ = ⟨∅⟩).symm

/-- Read the actual mark in the retained root vertex, keeping the original host and positions. -/
def retainedMark : P.toSchemeProjection.Retained M.Y M.bIdx := fun j =>
  ⟨⟨∅⟩, cast (congrArg (fun v => ((C.W.asSystem M.hμ M.Y).obj v).carrier)
    (P.mark_vertex_root it M j)) (M.b j).2⟩

theorem full_retainedMark : P.toSchemeProjection.full (P.retainedMark it M) = M.b :=
  funext fun j => Sigma.ext (P.mark_vertex_root it M j).symm (cast_heq _ _)

/-- Identify the positions of the original mark with the assignment on the projected base. -/
def projectedPositions : M.bIdx ≃ (q.assign _ (P.obj M.X)).idx :=
  ((M.realEq.trans (p.arity _ M.X)).trans (finCongr P.lifts.choose)).trans
    (q.arity _ (P.obj M.X)).symm

/-- At an amalgamation level the projected tuple realizes the target prescription in order.
The lift supplies a common retained representative, not an equality of its two hosts. -/
theorem projectedRealizes (hC : IsWorkingPackage C.W) (hD : IsWorkingPackage D.W)
    (aC : General.AmalgamationAt C.W M.hμ) (aD : General.AmalgamationAt D.W (P.levels M.hμ)) :
    SameGaloisType (asTuple (P.arr _ _ M.incl M.incl_arrow) (P.arr_permitted _ _ _ _)
      (P.toSchemeProjection.proj (P.retainedMark it M))) (q.assign _ (P.obj M.X))
      (P.projectedPositions M) (Equiv.refl _) := by
  let π := P.toSchemeProjection
  let m : π.RetainedOver M.hμ M.X := ⟨M.μ, M.hμ, M.Y, M.incl, M.incl_arrow, M.bIdx,
    P.retainedMark it M⟩
  obtain ⟨t, e, ht, hfull, hproj⟩ := P.lifts.choose_spec M.μ M.hμ M.X
  have hm : SameGaloisType m.toFull (p.assign M.hμ M.X) M.realEq (Equiv.refl _) := by
    change SameGaloisType (asTuple M.incl M.incl_arrow (π.full (P.retainedMark it M))) _ _ _
    rw [show π.full (P.retainedMark it M) = M.b from P.full_retainedMark it M]
    exact M.realizes
  have hmt := infra_79s_trans_at hC aC (p.assign_level _ _) (p := m.toFull) le_rfl ht.le
    hm hfull.symm
  have hd := π.sameGaloisType_toProj P.comparison m t _ _ hmt
  let σ := ((p.arity _ M.X).trans (finCongr P.lifts.choose)).trans (q.arity _ (P.obj M.X)).symm
  have hmt' := infra_79s_sameGalois_reindex hd σ (P.projectedPositions M)
    ((e.trans (finCongr P.lifts.choose)).trans (q.arity _ (P.obj M.X)).symm)
    (fun _ => rfl) (by
      intro j
      let a := (finCongr P.lifts.choose).symm ((q.arity _ (P.obj M.X)) j)
      exact congrArg e.symm ((p.arity _ M.X).apply_symm_apply a).symm)
  exact infra_79s_trans_at hD aD ht (p := m.toProj) le_rfl (q.assign_level _ _).le hmt' hproj

/-- The level conditions for projecting *every* marked pair, independent of the next increment. -/
structure PairLevel {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) : Prop where
  sourceAmalg : General.AmalgamationAt C.W hμ
  targetAmalg : General.AmalgamationAt D.W (P.levels hμ)
  isolation : ∀ (X : C.W.Object μ hμ) (t : P.toSchemeProjection.RetainedOver hμ X)
    {α β : Type u} (e : t.idx ≃ α ⊕ β), t.ν = μ → #t.idx < μ →
    IsRelativelyIsolated t.toFull e → IsRelativelyIsolated t.toProj e

theorem pairLevels [CategoricalUnbounded K] (hC : IsWorkingPackage C.W) (hD : IsWorkingPackage D.W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass C.W.eligible R) :
    ∃ T, EligibleSubclass R T ∧ ∀ μ ∈ T, ∀ hμ : μ ∈ C.W.eligible, P.PairLevel hμ := by
  have hRD : EligibleSubclass D.W.eligible R := ⟨fun _ h => P.levels (hR.1 h), hR.2⟩
  obtain ⟨U, hU, iso⟩ := P.toSchemeProjection.projects_isolation hC hD P.comparison R hR
  obtain ⟨V, hV, src⟩ := infra_79s_amalgam_subclass C.W hC R hR
  obtain ⟨T, hT, tgt⟩ := infra_79s_amalgam_subclass D.W hD R hRD
  exact ⟨U ∩ (V ∩ T), hU.inter (hV.inter hT), fun μ ⟨u, v, t⟩ hμ =>
    ⟨src μ v hμ, tgt μ t _, iso μ u hμ⟩⟩

/-- D8 for the actual mark and an arbitrary bounded tuple in the projected upper object. -/
theorem projectedDominated (level : P.PairLevel M.hμ) :
    AllDominated (P.arr _ _ M.incl M.incl_arrow) (P.arr_permitted _ _ _ _) M.bIdx
      (P.toSchemeProjection.proj (P.retainedMark it M)) := by
  intro β c hc
  let π := P.toSchemeProjection
  let b := P.retainedMark it M
  let z := π.unproj (X := M.Y) c
  let t : π.RetainedOver M.hμ M.X := ⟨M.μ, M.hμ, M.Y, M.incl, M.incl_arrow, M.bIdx ⊕ β,
    Sum.elim b z⟩
  have hfull : π.full t.val = seqJoint M.b (π.full z) := by
    funext j
    cases j with
    | inl k => exact congrFun (P.full_retainedMark it M) k
    | inr k => rfl
  have hproj : π.proj t.val = seqJoint (π.proj b) c := by
    funext j
    cases j with
    | inl k => rfl
    | inr k => exact congrFun (π.proj_unproj c) k
  have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (p.arity _ M.X)).symm
  have hb := (Cardinal.lt_aleph0_of_finite M.bIdx).trans_le (C.W.eligible_infinite _ M.hμ)
  have hi : #t.idx < M.μ := by
    change #(M.bIdx ⊕ β) < M.μ
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (C.W.eligible_infinite _ M.hμ) hb hc
  have src : IsRelativelyIsolated t.toFull (Equiv.refl (M.bIdx ⊕ β)) := by
    change IsRelativelyIsolated (asTuple M.incl M.incl_arrow (π.full t.val)) _
    rw [hfull]
    exact M.dominated β (π.full z) hc
  have tgt := level.isolation M.X t _ rfl hi src
  change IsRelativelyIsolated (asTuple _ _ (π.proj t.val)) (Equiv.refl (M.bIdx ⊕ β)) at tgt
  rwa [hproj] at tgt

/-- Form the projected marked pair after deleting an axis. -/
def projectPair (hC : IsWorkingPackage C.W) (hD : IsWorkingPackage D.W)
    (level : P.PairLevel M.hμ) : MarkedPair K _ D.W q where
  μ := M.μ
  hμ := P.levels M.hμ
  X := P.obj M.X
  Y := P.obj M.Y
  incl := P.arr _ _ M.incl M.incl_arrow
  incl_arrow := P.arr_permitted _ _ _ _
  bIdx := M.bIdx
  b := P.toSchemeProjection.proj (P.retainedMark it M)
  realEq := P.projectedPositions M
  realizes := P.projectedRealizes it M hC hD level.sourceAmalg level.targetAmalg
  dominated := P.projectedDominated it M level

variable {M} {N : MarkedPair K _ C.W p} (a : MarkedArrow K _ C.W p M N)
  (hC : IsWorkingPackage C.W) (hD : IsWorkingPackage D.W)
  (lm : P.PairLevel M.hμ) (ln : P.PairLevel N.hμ)

/-- Project both legs of a commuting square, retaining its original mark positions. -/
def projectArrow : MarkedArrow K _ D.W q (P.projectPair it M hC hD lm)
    (P.projectPair it N hC hD ln) where
  onX := P.arr _ _ a.onX a.onX_arrow
  onY := P.arr _ _ a.onY a.onY_arrow
  onX_arrow := P.arr_permitted _ _ _ _
  onY_arrow := P.arr_permitted _ _ _ _
  comm := by
    change (P.arr _ _ M.incl _).comp (P.arr _ _ a.onY _) =
      (P.arr _ _ a.onX _).comp (P.arr _ _ N.incl _)
    rw [← P.toSchemeProjection.arr_comp, ← P.toSchemeProjection.arr_comp]
    congr 1
    exact a.comm
  markMap := a.markMap
  preserves_mark j := by
    have eq : a.onY.mapOcc (P.toSchemeProjection.full (P.retainedMark it M) j) =
        P.toSchemeProjection.full (P.retainedMark it N) (a.markMap j) := by
      rw [P.full_retainedMark, P.full_retainedMark]
      exact a.preserves_mark j
    exact congrArg (Sigma.mk _) ((P.arr_comm _ _ a.onY a.onY_arrow _ _).trans
      (congrArg (P.iso N.Y _) (eq_of_heq (Sigma.mk.inj eq).2)))

theorem projectArrow_pos (ha : a.markMap =
    (M.realEq.trans (p.arity _ M.X)).trans (N.realEq.trans (p.arity _ N.X)).symm) :
    let M' := P.projectPair it M hC hD lm
    let N' := P.projectPair it N hC hD ln
    (P.projectArrow it a hC hD lm ln).markMap =
      (M'.realEq.trans (q.arity _ M'.X)).trans (N'.realEq.trans (q.arity _ N'.X)).symm := by
  change a.markMap = ((P.projectedPositions M).trans (q.arity _ (P.obj M.X))).trans
    ((P.projectedPositions N).trans (q.arity _ (P.obj N.X))).symm
  rw [ha]
  ext j
  simp [projectedPositions]

end AEC.CubeScheme.AxisDeletion
