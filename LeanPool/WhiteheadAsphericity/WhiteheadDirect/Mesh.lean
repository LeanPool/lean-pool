/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TriangleWord
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Geometry

/-!
# Edges and faces of a possibly infinite open cover

The cover need not be finite. The index types of its presentation
live in the same universe as the vertices.
-/
@[expose] public section

open Set Topology
namespace WhiteheadDirect.Mesh
universe u

variable {X J : Type*} [LinearOrder J] (U : J → Set X)

/-- The ordered pairs of cover indices with nonempty intersection. -/
abbrev E := {e : J × J // e.1 < e.2 ∧ (U e.1 ∩ U e.2).Nonempty}
/-- The ordered triples of cover indices with nonempty triple intersection. -/
abbrev F := {t : J × J × J // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  (U t.1 ∩ U t.2.1 ∩ U t.2.2).Nonempty}

/-- The first vertex of an oriented mesh edge. -/
def a (e : E U) := e.val.1
/-- The second vertex of an oriented mesh edge. -/
def b (e : E U) := e.val.2

theorem ab_nonempty (t : F U) : (U t.val.1 ∩ U t.val.2.1).Nonempty := by
  obtain ⟨x,h,_⟩ := t.property.2.2
  exact ⟨x,h⟩

theorem bc_nonempty (t : F U) : (U t.val.2.1 ∩ U t.val.2.2).Nonempty := by
  obtain ⟨x,⟨_,h⟩,k⟩ := t.property.2.2
  exact ⟨x,h,k⟩

theorem ac_nonempty (t : F U) : (U t.val.1 ∩ U t.val.2.2).Nonempty := by
  obtain ⟨x,⟨h,_⟩,k⟩ := t.property.2.2
  exact ⟨x,h,k⟩

/-- The edge joining the first and second vertices of the face. -/
def ab (t : F U) : E U :=
  ⟨(t.val.1,t.val.2.1),t.property.1,ab_nonempty U t⟩

/-- The edge joining the second and third vertices of the face. -/
def bc (t : F U) : E U :=
  ⟨(t.val.2.1,t.val.2.2),t.property.2.1,bc_nonempty U t⟩

/-- The edge joining the first and third vertices of the face. -/
def ac (t : F U) : E U :=
  ⟨(t.val.1,t.val.2.2),t.property.1.trans t.property.2.1,ac_nonempty U t⟩

/-- The free-group relator around a triangular face of the cover. -/
def rel := triangle (ab U) (bc U) (ac U)

omit [LinearOrder J] in
/-- At most three different members of the cover may contain any point. -/
def OrderThree (U : J → Set X) : Prop :=
  ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l

end WhiteheadDirect.Mesh
