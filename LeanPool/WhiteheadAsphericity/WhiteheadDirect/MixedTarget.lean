/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Bigon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanSpace

/-!
# Forgetting a split name on the target

The new letter and the old one project to the same loop. The target
bigon projects to that loop at the radial parameter. To check the
boundary of a target disk, lift it to a single source copy and use
the formula on the source graph.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Mixed
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {i : Fin m.dirs} {H : Finset (Fin m.positions)}
    {positive : 0 < (mixedEdges m.X i H).card} (S : (P.mixedPlan i H positive).Space.{u})

private theorem walks_cover (x : S.G.space) :
    ∃ a t, (P.mixedPlan i H positive).walk S.G a t = x := by
  rcases S.G.cover x with ⟨j, rfl⟩|⟨e, t, rfl⟩
  · obtain ⟨e, _⟩ := Finset.card_pos.mp positive
    obtain ⟨a, rfl⟩ := (Relabel.graph P).onto m.sf m.sc e j
    exact ⟨(.inl a.1, a.2), 0, (P.mixedPlan i H positive).walk_zero S.G _⟩
  · exact ⟨(e, true), t, rfl⟩

private theorem positive_name (e : ↥(mixedEdges m.X i H)) :
    m.X.letter (m.X.label (e.val, m.plus e.val)) = m.X.letter i := by
  have h := m.mixedName_old i H (.inl e.val)
  rw [m.mixedName_left i H e] at h
  exact (m.edge_letter (e.val, m.plus e.val)).symm.trans h.symm

theorem target (p : C(S.A.stage.carrier, m.src.carrier))
    (low : ∀ a t, p (S.A.base ((P.mixedPlan i H positive).walk S.G a t)).val =
      m.walk P.src.edge (m.forgetE i H a.1, a.2) t)
    (disk : ∀ j z, p (S.A.disks.chart (.inl j) z) = m.faceAt (P.face j) z)
    (big : ∀ e z, p (S.A.disks.chart (.inr e) z) =
      m.walk P.src.edge (e.val, m.plus e.val) (Bigon.clock z)) :
    ∃ r : C(S.B.stage.carrier, m.tgt.carrier), m.f.comp p = r.comp S.f := by
  obtain ⟨h, _, hl⟩ := S.B.b.glue P.tgt.marking.pt
    (fun name => P.tgt.marking.b.edge (name.getD (m.X.letter i)))
  let l := (incl P.tgt.disks.lower).comp h
  let W := P.mixedPlan i H positive
  have onGraph (x : S.A.disks.lower) :
      ∃ y : S.B.disks.lower, S.f x.val = y.val ∧ m.f (p x.val) = l y := by
    obtain ⟨g, rfl⟩ := S.A.base.surjective x
    obtain ⟨a, t, rfl⟩ := walks_cover S g
    refine ⟨_, S.edge a t, ?_⟩
    rw [low, P.src.reads, P.signed]
    unfold l
    rw [ContinuousMap.comp_apply, hl]
    have name : (W.label a).1.getD (m.X.letter i) =
        m.X.letter (m.X.label (m.forgetE i H a.1, a.2)) :=
      (m.mixedName_old i H a.1).trans (m.edge_letter (m.forgetE i H a.1, a.2))
    rw [name]
    rfl
  let bigon := (incl P.tgt.disks.lower).comp
    ((P.tgt.marking.b.edge (m.X.letter i)).toContinuousMap.comp Bigon.clock)
  let d : Fin m.faces ⊕ Unit → C(Disk 2, m.tgt.carrier) :=
    Sum.elim P.tgt.disks.chart (fun _ => bigon)
  have onDisk (j : Σ j, Fin (W.k j)) (z : Disk 2) :
      m.f (p (S.A.disks.chart (W.face j) z)) = d j.1 z := by
    rcases j with ⟨j|⟨⟩, k⟩
    · change m.f (p (S.A.disks.chart (.inl ⟨j, k⟩) z)) = P.tgt.disks.chart j z
      rw [disk, P.maps]
    · change m.f (p (S.A.disks.chart (.inr (m.mixedCopy i H k)) z)) = bigon z
      rw [big, P.src.reads, P.signed, positive_name, m.plus_label, ite_eq_left rfl]
      rfl
  have rim (j : Fin m.faces ⊕ Unit) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d j z = l ⟨S.B.disks.chart j z, S.B.disks.boundary j z hz⟩ := by
    let a : Σ j, Fin (W.k j) := ⟨j, ⟨0, W.pos j⟩⟩
    obtain ⟨y, hg, hy⟩ := onGraph ⟨S.A.disks.chart (W.face a) z, S.A.disks.boundary _ _ hz⟩
    have he : y = ⟨S.B.disks.chart j z, S.B.disks.boundary j z hz⟩ :=
      Subtype.ext (hg.symm.trans (S.disk a z))
    exact (onDisk a z).symm.trans (hy.trans (congrArg l he))
  obtain ⟨r, base, chart⟩ := Cells.glue S.B.disks l d rim
  refine ⟨r, ContinuousMap.ext ?_⟩
  intro x
  obtain ⟨y|⟨j, z⟩, rfl⟩ := S.A.disks.quotient.surjective x
  · obtain ⟨b, hb, hy⟩ := onGraph y
    change m.f (p y.val) = r (S.f y.val)
    rw [hb, base, hy]
  · obtain ⟨a, rfl⟩ := W.face.surjective j
    change m.f (p (S.A.disks.chart (W.face a) z)) = r (S.f (S.A.disks.chart (W.face a) z))
    rw [onDisk, S.disk, chart]

end WhiteheadDirect.Model.Polygon.Mixed
