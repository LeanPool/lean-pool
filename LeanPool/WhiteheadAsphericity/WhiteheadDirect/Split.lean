/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PureSplit
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedSource
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedTarget
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedEquiv
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedCounts
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedAmbient

/-!
# Letter splitting for every partition of its positions

In the mixed case the projection collapses all the parallel bigons.
Its homotopy inverse witnesses connectedness of the new source.
Both projections commute with the map on entire characteristic disks.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

theorem connected_of_equiv {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    (E : ContinuousMap.HomotopyEquiv U X) (hc : ConnectedSpace X) : ConnectedSpace U := by
  let : ConnectedSpace X := hc
  have bridge (x : U) : connectedComponent x = connectedComponent (E.invFun (E.toFun x)) := by
    let H := E.left_inv.some.evalAt x
    exact connectedComponent_eq ((isPreconnected_range H.continuous).subset_connectedComponent
      ⟨1, H.target⟩ ⟨0, H.source⟩)
  have : PreconnectedSpace U := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro x
    apply Set.eq_univ_of_forall
    intro y
    have h : E.invFun (E.toFun y) ∈ connectedComponent (E.invFun (E.toFun x)) :=
      (isPreconnected_range E.invFun.continuous).subset_connectedComponent
        ⟨E.toFun x, rfl⟩ ⟨E.toFun y, rfl⟩
    rw [bridge x, connectedComponent_eq h, ← bridge y]
    exact mem_connectedComponent
  exact ⟨hc.toNonempty.map E.invFun⟩

include P in
theorem split_mixed (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (positive : 0 < (mixedEdges m.X i H).card) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (SplitReindex m n i H) ∧ Projects m n := by
  obtain ⟨a, _⟩ := Finset.card_pos.mp positive
  have : Nonempty (Fin m.vertices) := ⟨m.X.vertex (a, true)⟩
  let W := P.mixedPlan i H positive
  obtain ⟨S⟩ := Plan.space.{u} W
  obtain ⟨q, s, sec, qe, se, cov, away⟩ := P.mixedGraph i H positive S
  obtain ⟨p, low, disk, big, onGraph⟩ := Mixed.source S q qe
  obtain ⟨E, eq⟩ := Mixed.equiv S p low disk big q s sec qe se cov away onGraph
  obtain ⟨r, comm⟩ := Mixed.target S p low disk big
  have sc := connected_of_equiv E m.sc
  obtain ⟨C⟩ := W.index
  let edge : m.mixedE i H := .inl a
  exact ⟨C.model S sc edge, C.marked S sc edge (P.mixedAmbient i H positive),
    ⟨P.mixedCounts i H positive C S sc edge⟩, E, r,
    show (m.f.comp E.toFun).Homotopic (r.comp S.f) by rw [eq, comm]⟩

include P in
theorem split (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (sub : H ⊆ m.X.occ (m.X.letter i)) (early : H.Nonempty)
    (late : (m.X.occ (m.X.letter i) \ H).Nonempty) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (SplitReindex m n i H) ∧ Projects m n := by
  rcases Nat.eq_zero_or_pos (mixedEdges m.X i H).card with h|h
  · exact P.split_pure i H sub early late h
  · exact P.split_mixed i H h

end WhiteheadDirect.Model.Polygon
