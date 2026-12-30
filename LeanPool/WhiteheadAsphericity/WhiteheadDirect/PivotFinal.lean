/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotEnd
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotLists
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanJoin

/-!
# The plan after contraction of the old pivot

The surviving words are nonempty by the ambient presentation.
Both ends of every retained lifted edge are the images of their old
ends under the graph quotient. The constant steps can thus be erased
without breaking any join, including the cyclic seam.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

theorem pivot_lift (p : m.pivotPos i H) (t : ℕ)
    (ht : t < m.X.k (m.expandOwner H (m.includePos i H p))) :
    (m.includeE i (m.pivotEnds i H p t).1, (m.pivotEnds i H p t).2) =
      m.expandEnds H (m.includePos i H p) t := by
  rcases p with p|p
  · rw [pivotEnds, dite_eq_left (m.off i p t ht)]
    rfl
  · rfl

theorem pivot_reads (p : m.pivotPos i H) (t : ℕ)
    (ht : t < m.X.k (m.expandOwner H (m.includePos i H p))) :
    m.pivotLabel i (m.pivotEnds i H p t) = m.pivotStart i H p := by
  rcases p with p|p
  · rw [pivotEnds, dite_eq_left (m.off i p t ht)]
    exact congrArg m.X.direction (m.disks.labels p.val t ht)
  · simp [pivotEnds, pivotLabel, pivotStart]

theorem pivot_erased (p : m.expandPos H) (t : ℕ) (ht : t < m.X.k (m.expandOwner H p))
    (gone : m.newKeep i H p = false) :
    (m.expandEnds H p t).1 ∈ m.pivotR i := by
  rcases p with p|p
  · change m.X.letter (m.X.label ((m.disks.endAt p t).1, true)) = _
    rw [m.edge_letter (m.disks.endAt p t), m.disks.labels _ _ ht]
    simpa [newKeep] using gone
  · cases gone

namespace Polygon

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

/-- The complete plan after expanding the cut and collapsing the old pivot edges. -/
def finalPlan (ess : m.Essential) (hi : i ∈ H) (ho : m.X.opp i ∉ H) :
    Plan (m.pivotV i H) (m.pivotE i) (Fin m.letters) (Fin m.faces)
      (m.pivotPos i H) (Σ j : Fin m.faces, Fin (m.X.k j)) where
  vertex := m.pivotVertex i H
  label := m.pivotLabel i
  start := m.pivotStart i H
  ends := m.pivotEnds i H
  owner p := m.expandOwner H (m.includePos i H p)
  k := m.X.k
  face := Equiv.refl _
  w j := (P.tgt.positions j).flatMap (m.pivotBlock i H)
  cycle := P.pivotCycle i H hi ho
  nodup := P.pivot_nodup i H
  pos := m.pos
  consistent := m.pivot_consistent i
  reads := m.pivot_reads i H
  joins := by
    refine Plan.drop_joins (P.expand H ess) (m.pivotDrop i H) (m.newKeep i H)
      (m.includePos i H) (P.pivotCycle i H hi ho) (m.pivotEnds i H)
      (P.new_list i H ess) (m.pivot_erased i H) ?_
    intro p t ht
    have eq := m.pivot_lift i H p t ht
    change _ = m.pivotPoint i H (m.expandVertex H (m.expandEnds H (m.includePos i H p) t)) ∧
      _ = m.pivotPoint i H (m.expandVertex H (reverseEnd (m.expandEnds H (m.includePos i H p) t)))
    rw [← eq]
    exact ⟨rfl, rfl⟩
  onto := by
    obtain ⟨v⟩ := m.has_vertex
    obtain ⟨a, _⟩ := m.incident ess v
    exact m.pivot_onto i P v a.1

end Polygon
end WhiteheadDirect.Model
