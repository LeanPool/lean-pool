/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RelabelMap
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RelabelProjection

/-!
# Polygonal marking after a consistent relabelling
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
    {g : C(m.src.carrier, B.stage.carrier)} (h : N.Realizes P B g) (edge : Fin m.edges)

/-- Equip the original source with the map to the relabeled target and the renamed diagram. -/
def model : Model.{u} where
  src := m.src
  tgt := B.stage
  sf := m.sf
  tf := B.finite
  sc := m.sc
  f := g
  onto := h.onto
  dirs := N.d
  letters := N.l
  vertices := m.vertices
  edges := m.edges
  faces := m.faces
  positions := m.positions
  X := (N.table P).diagram
  W := (N.table P).words
  back := (N.table P).back
  disks := (N.table P).disks
  pos := m.pos
  incident _ := (graph P).onto m.sf m.sc edge
  vert := m.vert

/-- The oriented generator path of the relabeled target. -/
def label (i : Fin N.d) : C(I, B.stage.carrier) :=
  if (N.dir i).2 then (incl B.disks.lower).comp (B.b.edge (N.dir i).1).toContinuousMap
  else (incl B.disks.lower).comp (B.b.edge (N.dir i).1).symm.toContinuousMap

theorem signs (i : Fin N.d) (t : I) :
    N.label P B i t = (B.b.edge (N.dir i).1
      (if (N.dir i).2 then t else unitInterval.symm t)).val := by
  unfold label
  split <;> rfl

theorem marked (amb : Ambient.{u} (fun j => readWord (N.table P).diagram
    ((P.tgt.positions j).map (N.table P).words.start))) :
    (N.model P B h edge).Marked := by
  have int (j : Fin m.faces) (p : Fin m.positions) (u v : List (Fin m.positions))
      (w : P.tgt.positions j = u ++ p :: v) (t s : I)
      (time : (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
      B.loop j s = B.b.edge (N.dir (N.dir.symm (N.pair p))).1
        (if (N.dir (N.dir.symm (N.pair p))).2 then t else unitInterval.symm t) := by
    rw [N.dir.apply_symm_apply]
    exact N.interval P B j p u v w t s time
  let R := intervalTarget (N.model P B h edge) P.tgt.positions P.tgt.unique P.tgt.owner B.disks
    B.pt B.b B.loop B.bottom B.sides int amb
  have reads (a : m.End) (t : I) :
      g (m.walk P.src.edge a t) = N.label P B ((N.table P).label a) t := by
    rw [h.reads, N.signs]
    simp only [table, Equiv.apply_symm_apply]
  let S : SourceData (N.model P B h edge) := {
    edge := P.src.edge
    label := N.label P B
    starts := (graph P).starts
    reads := reads
    incidence := P.src.incidence }
  exact ⟨⟨S, R, P.face, N.signs P B, h.disk, P.order, P.bottom, P.sides⟩⟩

theorem projects : Projects m (N.model P B h edge) := by
  obtain ⟨r, eq⟩ := N.project P B edge g h.reads h.disk
  exact ⟨.refl _, r, show m.f.Homotopic (r.comp g) by rw [eq]⟩

end Relabel
end WhiteheadDirect.Model.Polygon
