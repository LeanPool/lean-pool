/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.VertexEnds

/-!
# Restriction of a polygonal map to the graphs

Every vertex of a connected source with an edge is an endpoint.
If no edge exists, then no target face has an attaching word.
Conversely an interior point of a source face maps into the
interior of the corresponding target face.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal
variable {m : Model.{u}} (P : Polygon m)

theorem graph_image (x : EdgeMap.graph m.src.carrier) : m.f x.val ∈ P.tgt.disks.lower := by
  have onEdge (a : m.End) (t : I) : m.f (m.walk P.src.edge a t) ∈ P.tgt.disks.lower := by
    rw [P.src.reads, P.signed]
    exact Subtype.property _
  rcases EdgeMap.cover x with ⟨v, rfl⟩|⟨e, t, rfl⟩
  · by_cases he : Nonempty (Fin m.edges)
    · let : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
      let := m.sc
      obtain ⟨g, b, hg⟩ := EdgeMap.vertex_incident (X := m.src.carrier)
        m.src.dim (P.src.edge he.some) v
      obtain ⟨i, rfl⟩ := P.src.edge.surjective g
      rw [← hg]
      exact onEdge (i, b) 0
    · obtain ⟨y|⟨j, z⟩, hy⟩ := P.tgt.disks.quotient.surjective (m.f (EdgeMap.point v).val)
      · rw [← hy]
        exact y.property
      · obtain ⟨p, _⟩ := m.W.nonempty j
        exact (he ⟨(m.disks.endAt p 0).1⟩).elim
  · obtain ⟨i, rfl⟩ := P.src.edge.surjective e
    exact onEdge (i, true) t

/-- The source graph is exactly the preimage of the bouquet. -/
theorem mem_graph_iff (x : m.src.carrier) :
    x ∈ EdgeMap.graph m.src.carrier ↔ m.f x ∈ P.tgt.disks.lower := by
  refine ⟨fun hx => P.graph_image ⟨x, hx⟩, ?_⟩
  let a := actualAttachment (X := m.src.carrier) 2 m.src.dim
  obtain ⟨y|⟨i, z⟩, rfl⟩ := a.quotient.surjective x
  · exact fun _ => y.property
  obtain ⟨j, rfl⟩ := P.face.surjective i
  change m.f (m.faceAt (P.face j) z) ∈ P.tgt.disks.lower → _
  rw [P.maps]
  intro hx
  rcases (Attachment.disk_norm_le z).lt_or_eq with hi|hb
  · exact (P.tgt.disks.interior _ _ hi hx).elim
  · exact a.boundary _ _ hb

/-- Restrict the model map on the source graph to the lower part of the target attachment. -/
def graphMap : C(EdgeMap.graph m.src.carrier, P.tgt.disks.lower) :=
  ⟨fun x => ⟨m.f x.val, P.graph_image x⟩,
    (m.f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem graphMap_val (x : EdgeMap.graph m.src.carrier) :
    (P.graphMap x).val = m.f x.val := rfl

theorem graphMap_onto : Function.Surjective P.graphMap := by
  intro y
  obtain ⟨x, hx⟩ := m.onto y.val
  exact ⟨⟨x, (P.mem_graph_iff x).mpr (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩

end WhiteheadDirect.Model.Polygon
