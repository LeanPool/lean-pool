/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Relabel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.LabelGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimSlide

/-!
# Extending a labelling across every disk

The square with the prescribed target disk commutes pointwise.
Parametrized edges determine the entire boundary, including the three
constant sides. No group presentation calculation is needed here.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m}

namespace Relabel
variable (N : Relabel m) (P : Polygon m)
    (B : WordRose.{u} (Fin m.faces) (Fin N.l) (N.word P))

/-- Conditions for a continuous map to realize a relabeling on the polygonal source. -/
structure Realizes (g : C(m.src.carrier, B.stage.carrier)) : Prop where
  onto : Function.Surjective g
  reads : ∀ a t, g (m.walk P.src.edge a t) = (B.b.edge (N.name a.1)
    (if (m.X.direction (m.X.label a)).2 then t else unitInterval.symm t)).val
  disk : ∀ j z, g (m.faceAt (P.face j) z) = B.disks.chart j.1 z

theorem realize : ∃ g, N.Realizes P B g := by
  obtain ⟨f, pt, reads⟩ := P.labelGraph B.b N.name
  have onto := P.label_onto B.b N.name N.onto f pt reads
  let A := actualAttachment (X := m.src.carrier) 2 m.src.dim
  let l := (incl B.disks.lower).comp f
  let d := fun i => B.disks.chart (P.face.symm i).1
  have bottom (j : Σ j : Fin m.faces, Fin (m.X.k j)) (s : I)
      (x : EdgeMap.graph m.src.carrier) (hx : x.val = m.faceAt (P.face j) (Rose.square s 0)) :
      B.disks.chart j.1 (Rose.square s 0) = l x := by
    obtain ⟨a, u, v, t, w, time⟩ := portion P j.1 s
    have own := (P.tgt.owner j.1 a).mp (by simp [w])
    have ht : j.2.val < m.X.k (m.X.owner a) := by rw [own]; exact j.2.isLt
    have eq : x = walkPoint P (m.disks.endAt a j.2.val) t := by
      apply Subtype.ext
      rw [hx, P.bottom j.1 j.2 a u v w t s time, walk_old]
    change _ = (f x).val
    rw [eq, reads, m.disks.labels a j.2.val ht, N.lift a _ ht, B.bottom, N.interval P B j.1 a u
      v w t s time]
  have rim (i : RelCWComplex.cell m.src.carrier 2) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d i z = l ⟨A.chart i z, A.boundary i z hz⟩ := by
    obtain ⟨j, rfl⟩ := P.face.surjective i
    let x : EdgeMap.graph m.src.carrier := ⟨A.chart (P.face j) z, A.boundary _ _ hz⟩
    let y : Period.S := ⟨z.val, by rw [Metric.mem_sphere, dist_zero_right]; exact hz⟩
    obtain ⟨s, r, eq, side⟩ := rimSlide_coords y
    have he : z = Rose.square s r := Subtype.ext eq
    have hx : x.val = m.faceAt (P.face j) (Rose.square s r) := congrArg (m.faceAt (P.face j)) he
    change B.disks.chart (P.face.symm (P.face j)).1 z = l x
    rw [P.face.symm_apply_apply, he]
    by_cases hr : r = 0
    · subst r
      exact bottom j s x hx
    · have h : s = 0 ∨ s = 1 ∨ r = 1 := by tauto
      rw [B.sides j.1 s r h, ← B.sides j.1 0 0 (.inl rfl)]
      exact bottom j 0 x (hx.trans (P.sides j s r h))
  obtain ⟨g, low, disk⟩ := Cells.glue A l d rim
  have maps (j : Σ j : Fin m.faces, Fin (m.X.k j)) (z : Disk 2) :
      g (m.faceAt (P.face j) z) = B.disks.chart j.1 z := by
    refine (disk (P.face j) z).trans ?_
    rw [show d (P.face j) = B.disks.chart j.1 by simp [d]]
  refine ⟨g, ?_, ?_, maps⟩
  · intro y
    obtain ⟨x|⟨j, z⟩, rfl⟩ := B.disks.quotient.surjective y
    · obtain ⟨a, rfl⟩ := onto x
      exact ⟨_, low a⟩
    · exact ⟨_, maps ⟨j, ⟨0, m.pos j⟩⟩ z⟩
  · intro a t
    rw [← walk_old P a t]
    exact (low (walkPoint P a t)).trans (congrArg Subtype.val (reads a t))

end Relabel
end WhiteheadDirect.Model.Polygon
