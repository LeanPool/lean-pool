/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CellRank
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OriginalGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ProperSupport

/-!
# Positive Euler characteristic of the union of closed source faces

A weight gives a circle map on the graph. Every two-cell records one
integer obstruction. Vanishing of those obstructions gives an extension
to the whole space. If the fundamental group has no infinite cyclic
quotient, the extension lifts and the weight is a vertex gradient.
Extending by zero lets us count just the edges and vertices of the faces.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
noncomputable section
namespace WhiteheadDirect
namespace CellEuler
open EdgeMap
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [CWComplex.Finite (univ : Set X)]

/-- The edge-to-face homomorphism that records the winding obstruction around the two-cells. -/
def obstruction (hd : DimLETwo (univ : Set X)) :
    (edge X → ℤ) →+ (RelCWComplex.cell (univ : Set X) 2 → ℤ) where
  toFun w j := Period.period ((phi w).comp (Cells.attach (actualAttachment 2 hd) j))
  map_zero' := by
    funext j
    rw [map_zero]
    exact map_zero Period.period
  map_add' w v := by
    funext j
    rw [map_add]
    exact map_add Period.period ((phi w).comp (Cells.attach (actualAttachment 2 hd) j))
      ((phi v).comp (Cells.attach (actualAttachment 2 hd) j))

variable [ConnectedSpace X] [LocallyPathConnectedSpace X]

theorem exact_at_edges (hd : DimLETwo (univ : Set X)) (x : X)
    (hn : ¬ MapsOntoZ (FundamentalGroup X x)) :
    CellRank.ExactAtEdges left right (obstruction hd) := by
  intro w hw
  let a := actualAttachment 2 hd
  have hp (j) : Period.period ((phi w).comp (Cells.attach a j)) = 0 := congrFun hw j
  choose d h using fun j => Period.extend _ (hp j)
  obtain ⟨f, hl, _⟩ := Cells.glue a (phi w) d
    (fun j z hz => h j ⟨z.val, by rw [mem_sphere, dist_zero_right]; exact hz⟩)
  obtain ⟨g, hg⟩ := Period.lift x hn f
  exact potential w (g.comp (incl a.lower)) (fun y => (hg y.val).trans (hl y))

end CellEuler

namespace Model.Polygon

theorem euler_positive {m : Model} (P : Polygon m) (ess : m.Essential) (z : m.NoZ) :
    m.X.usedEdges.card < m.X.usedVertices.card + ∑ j, m.X.k j := by
  obtain ⟨j⟩ := P.exists_face ess z
  obtain ⟨p, _⟩ := m.W.nonempty j
  have used : (m.disks.endAt p 0).1 ∈ m.X.usedEdges :=
    m.X.mem_usedEdges.mpr ((m.disks.uses_iff _).mp ⟨p, 0, m.pos _, rfl⟩)
  let endpoint (b : Bool) (e : ↥m.X.usedEdges) : ↥m.X.usedVertices :=
    ⟨m.X.vertex (e.val, b), Finset.mem_image.mpr
      ⟨(e.val, b), Finset.mem_product.mpr ⟨e.property, Finset.mem_univ _⟩, rfl⟩⟩
  let : Nonempty ↥m.X.usedVertices := ⟨endpoint true ⟨_, used⟩⟩
  obtain ⟨x, hx⟩ := z
  let := m.src.internal
  let : CWComplex.Finite (univ : Set m.src.carrier) := Model.finite_internal _ m.sf
  let := m.sc
  let := m.src.localPathConnected
  let : Finite (RelCWComplex.cell (univ : Set m.src.carrier) 2) :=
    RelCWComplex.FiniteType.finite_cell 2
  let : Fintype (RelCWComplex.cell (univ : Set m.src.carrier) 2) := Fintype.ofFinite _
  let G := Relabel.graph P
  have he : Nat.card ↥m.X.usedEdges < Nat.card ↥m.X.usedVertices +
      Nat.card (RelCWComplex.cell m.src.carrier 2) := by
    refine CellRank.bound_on (CellEuler.exact_at_edges (X := m.src.carrier) m.src.dim x hx)
      (fun e : ↥m.X.usedEdges => G.edge e.val) (fun _ _ h => Subtype.ext (G.edge.injective h))
      (fun v : ↥m.X.usedVertices => G.vert v.val) (endpoint true) (endpoint false) ?_ ?_
    all_goals
      intro e
      simp only [endpoint, ← P.graph_vertex]
      simp [GraphIndex.vertex, G]
  rw [← Nat.card_congr P.face, Nat.card_sigma] at he
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin] using he

end Model.Polygon
end WhiteheadDirect
