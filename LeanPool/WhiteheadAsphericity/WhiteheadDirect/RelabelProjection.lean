/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Relabel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.LabelGraph

/-!
# Projection after relabelling

Forget the new names on the bouquet. On both the old and new targets
use the same disk indices and characteristic coordinates. To check a
boundary value, pull it back along any one of the source copies of that
disk and use the agreement already proved on the source graph.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Relabel
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (N : Relabel m) (P : Polygon m)
  (B : WordRose.{u} (Fin m.faces) (Fin N.l) (N.word P))

/-- The original polygonal map factors through any compatible relabelling. -/
theorem project (edge : Fin m.edges) (g : C(m.src.carrier, B.stage.carrier))
    (reads : ∀ a t, g (m.walk P.src.edge a t) =
      (B.b.edge (N.name a.1) (if (m.X.direction (m.X.label a)).2 then t else σ t)).val)
    (disk : ∀ j z, g (m.faceAt (P.face j) z) = B.disks.chart j.1 z) :
    ∃ r : C(B.stage.carrier, m.tgt.carrier), m.f = r.comp g := by
  obtain ⟨h, _, hl⟩ := B.b.glue P.tgt.marking.pt (fun i => P.tgt.marking.b.edge (N.forget i))
  let l := (incl P.tgt.disks.lower).comp h
  have onEdge (a : m.End) (t : I) :
      ∃ y : B.disks.lower, g (m.walk P.src.edge a t) = y.val ∧
        m.f (m.walk P.src.edge a t) = l y := by
    refine ⟨_, reads a t, ?_⟩
    rw [P.src.reads, P.signed]
    unfold l
    rw [ContinuousMap.comp_apply, hl, N.oldEnd]
    rfl
  have onGraph (x : EdgeMap.graph m.src.carrier) :
      ∃ y : B.disks.lower, g x.val = y.val ∧ m.f x.val = l y := by
    rcases EdgeMap.cover x with ⟨v, rfl⟩|⟨e, t, rfl⟩
    · let : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
      let := m.sc
      obtain ⟨e, b, he⟩ := EdgeMap.vertex_incident (X := m.src.carrier)
        m.src.dim (P.src.edge edge) v
      obtain ⟨i, rfl⟩ := P.src.edge.surjective e
      rw [← he]
      exact onEdge (i, b) 0
    · obtain ⟨i, rfl⟩ := P.src.edge.surjective e
      exact onEdge (i, true) t
  let a := actualAttachment (X := m.src.carrier) 2 m.src.dim
  have rim (j : Fin m.faces) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      P.tgt.disks.chart j z = l ⟨B.disks.chart j z, B.disks.boundary j z hz⟩ := by
    let i : Σ j : Fin m.faces, Fin (m.X.k j) := ⟨j, ⟨0, m.pos j⟩⟩
    obtain ⟨y, hg, hy⟩ := onGraph ⟨a.chart (P.face i) z, a.boundary _ _ hz⟩
    change g (m.faceAt (P.face i) z) = y.val at hg
    have he : y = ⟨B.disks.chart j z, B.disks.boundary j z hz⟩ :=
      Subtype.ext (hg.symm.trans (disk i z))
    exact (P.maps i z).symm.trans (hy.trans (congrArg l he))
  obtain ⟨r, low, chart⟩ := Cells.glue B.disks l P.tgt.disks.chart rim
  refine ⟨r, ContinuousMap.ext ?_⟩
  intro x
  obtain ⟨w|⟨i, z⟩, rfl⟩ := a.quotient.surjective x
  · obtain ⟨y, hg, hy⟩ := onGraph w
    change m.f w.val = r (g w.val)
    rw [hg, low, hy]
  · obtain ⟨j, rfl⟩ := P.face.surjective i
    change m.f (m.faceAt (P.face j) z) = r (g (m.faceAt (P.face j) z))
    rw [P.maps, disk, chart]

end WhiteheadDirect.Model.Polygon.Relabel
