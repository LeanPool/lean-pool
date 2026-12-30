/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotGraphData

/-!
# The two graph collapses in a pivot

Forgetting the side contracts the new joining edges. In the other
projection we keep these edges and contract the old pivot edges.
We take the quotient by the components of the latter subgraph.
-/

@[expose] public section

open Set
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

/-- Identify the edges left after collapsing the added connectors with the old edges. -/
def oldEdges : {e // e ∉ m.oldR} ≃ Fin m.edges where
  toFun := by
    rintro ⟨e|j, h⟩
    · exact e
    · exact (h trivial).elim
  invFun e := ⟨.inl e, fun h => h.elim⟩
  left_inv := by
    rintro ⟨e|j, h⟩
    · rfl
    · exact (h trivial).elim
  right_inv _ := rfl

theorem oldR_ends (e : m.oldR) (b : Bool) :
    (m.expandVertex H (e.val, true)).1 = (m.expandVertex H (e.val, b)).1 := by
  rcases e with ⟨e|j, h⟩
  · exact False.elim h
  · rfl

theorem oldR_same (r : Fin m.vertices × Bool → Fin m.vertices × Bool → Prop) (_ : Equivalence r)
    (glue : ∀ (e : m.oldR) (b c : Bool),
      r (m.expandVertex H (e.val, b)) (m.expandVertex H (e.val, c)))
    (x y : Fin m.vertices × Bool) (he : x.1 = y.1) : r x y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨x, y⟩
  change a = x at he
  subst x
  simpa only [expandVertex, Bool.not_not] using glue ⟨.inr a, trivial⟩ (!b) (!y)

theorem oldEdges_ends (e : {e // e ∉ m.oldR}) (b : Bool) :
    (m.expandVertex H (e.val, b)).1 = m.X.vertex (m.oldEdges e, b) := by
  rcases e with ⟨e|j, h⟩
  · rfl
  · exact (h trivial).elim

/-- Collapse the added connectors to recover the original graph. -/
def oldDrop : GraphDrop (m.expandVertex H) m.X.vertex where
  R := m.oldR
  point := Prod.fst
  edge := m.oldEdges
  onto j := ⟨(j, false), rfl⟩
  erased_ends := m.oldR_ends H
  same := m.oldR_same H
  ends := m.oldEdges_ends H

theorem old_matching :
    Set.InjOn (m.expandVertex H) {a | a.1 ∈ (m.oldDrop H).R} := by
  rintro ⟨e|a, b⟩ h ⟨f|j, c⟩ k he
  · exact False.elim h
  · exact False.elim h
  · exact False.elim k
  · change (a, !b) = (j, !c) at he
    obtain ⟨rfl, hbc⟩ := Prod.mk.inj he
    have hb : b = c := by simpa using congrArg Bool.not hbc
    rw [hb]

theorem includeE_keep (e : m.pivotE i) : m.includeE i e ∉ m.pivotR i := by
  rcases e with e|j
  · exact e.property
  · exact fun h => h.elim

/-- Identify the retained edges of the expanded graph with the edges of the pivoted graph. -/
def pivotEdges : {e // e ∉ m.pivotR i} ≃ m.pivotE i where
  toFun := by
    rintro ⟨e|j, h⟩
    · exact .inl ⟨e, h⟩
    · exact .inr j
  invFun e := ⟨m.includeE i e, m.includeE_keep i e⟩
  left_inv := by rintro ⟨e|j, h⟩ <;> rfl
  right_inv := by rintro (⟨e, h⟩|j) <;> rfl

/-- Collapse the old pivot edges to obtain the graph after the pivot. -/
def pivotDrop : GraphDrop (m.expandVertex H) (m.pivotVertex i H) where
  R := m.pivotR i
  point := m.pivotPoint i H
  edge := m.pivotEdges i
  onto := m.pivotPoint_onto i H
  erased_ends e b := Quot.sound (show m.pivotRel i H _ _ from ⟨e, true, b, rfl, rfl⟩)
  same := by
    intro r hr glue x y he
    let s : Setoid (Fin m.vertices × Bool) := ⟨r, hr⟩
    let f : m.pivotV i H → Quotient s := Quot.lift (Quotient.mk s) (by
      rintro _ _ ⟨e, b, c, rfl, rfl⟩
      exact Quotient.sound (glue e b c))
    exact (@Quotient.eq _ s x y).mp (congrArg f he)
  ends := by rintro ⟨e|j, h⟩ b <;> rfl

end WhiteheadDirect.Model
