/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotGraphData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PureNames

/-!
# Retained edge ends and the orientation of a pivot

Every new connector is oriented from the complement of the cut into
the cut. Its positive traversal receives the signed pivot direction,
including when that direction is inverse to the chosen generator.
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

/-- Label a retained old edge flag or a newly introduced connecting edge flag. -/
def pivotLabel : m.pivotE i × Bool → Fin m.letters × Bool
  | (.inl e, b) => m.X.direction (m.X.label (e.val, b))
  | (.inr _, b) => m.X.direction (if b then i else m.X.opp i)

/-- Trace the flag belonging to a pivoted occurrence on the specified disk copy. -/
def pivotEnds : m.pivotPos i H → ℕ → m.pivotE i × Bool
  | .inl p, t =>
      let a := m.disks.endAt p.val t
      if h : m.X.letter (m.X.label (a.1, true)) ≠ m.X.letter i then (.inl ⟨a.1, h⟩, a.2)
      else (.inr (m.X.vertex a), a.2)
  | .inr p, t => (.inr (m.X.vertex (m.disks.endAt p.val t)), decide (m.W.start p.val ∈ H))

theorem off (p : {p : Fin m.positions // m.X.letter (m.W.start p) ≠ m.X.letter i})
    (t : ℕ) (ht : t < m.X.k (m.X.owner p.val)) :
    m.X.letter (m.X.label ((m.disks.endAt p.val t).1, true)) ≠ m.X.letter i := by
  rw [m.edge_letter (m.disks.endAt p.val t), m.disks.labels p.val t ht]
  exact p.property

theorem pivot_consistent (e : m.pivotE i) (b : Bool) :
    m.pivotLabel i (e, !b) = ((m.pivotLabel i (e, b)).1, !(m.pivotLabel i (e, b)).2) := by
  cases e with
  | inl e => simp only [pivotLabel, m.disks.consistent, CyclicTowers.Counting.Diagram.letter,
    CyclicTowers.Counting.Diagram.opp,
      Equiv.apply_symm_apply]
  | inr v => cases b <;> simp [pivotLabel, CyclicTowers.Counting.Diagram.letter,
    CyclicTowers.Counting.Diagram.opp]

theorem pivot_onto (P : m.Polygon) (v : Fin m.vertices) (e : Fin m.edges) :
    Function.Surjective (fun a => (m.pivotLabel i (a, true)).1) := by
  intro l
  by_cases h : l = m.X.letter i
  · exact ⟨.inr v, h.symm⟩
  obtain ⟨a, rfl⟩ := P.letters_onto e l
  exact ⟨.inl ⟨a, h⟩, rfl⟩

end WhiteheadDirect.Model
