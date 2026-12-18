/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotBaseVertex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphDrop
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BouquetGraph

/-!
# The two projections from the expanded target graph

One projection contracts the joining edge. The other contracts the
pivot edge, keeping the joining edge in the pivot letter's slot.
Both contracted edges have opposite vertices at their ends.
-/

@[expose] public section

open Set CyclicTowers.Counting
noncomputable section
namespace WhiteheadDirect.Model
universe u

/-- Collapse the edge joining the two vertices of the expanded bouquet. -/
def collapsePair {A B : Type} (v : A × Bool → Bool) (a : A)
    (ends : Function.Surjective (fun b => v (a, b)))
    (edge : {e // e ∉ ({a} : Set A)} ≃ B) :
    GraphDrop v (fun _ : B × Bool => ()) where
  R := {a}
  point _ := ()
  edge := edge
  onto _ := ⟨true, rfl⟩
  erased_ends _ _ := rfl
  same := by
    intro r _ glue x y _
    obtain ⟨b, rfl⟩ := ends x
    obtain ⟨c, rfl⟩ := ends y
    exact glue ⟨a, rfl⟩ b c
  ends _ _ := rfl

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

/-- Index the edges of the original bouquet after discarding the added connecting edge. -/
def oldBaseEdges :
    {e // e ∉ ({.inr ()} : Set (Fin m.letters ⊕ Unit))} ≃ Fin m.letters where
  toFun := by
    rintro ⟨l|⟨⟩, h⟩
    · exact l
    · exact (h rfl).elim
  invFun l := ⟨.inl l, by simp⟩
  left_inv := by
    rintro ⟨l|⟨⟩, h⟩
    · rfl
    · exact (h rfl).elim
  right_inv _ := rfl

/-- Index the edges of the pivoted bouquet after discarding the old pivot generator. -/
def newBaseEdges :
    {e // e ∉ ({.inl (m.X.letter i)} : Set (Fin m.letters ⊕ Unit))} ≃ Fin m.letters where
  toFun e := Sum.elim id (fun _ => m.X.letter i) e.val
  invFun l :=
    if h : l = m.X.letter i then ⟨.inr (), by simp⟩ else ⟨.inl l, by simpa using h⟩
  left_inv := by
    rintro ⟨l|⟨⟩, h⟩
    · have ne : l ≠ m.X.letter i := by simpa using h
      simp [ne]
    · simp
  right_inv := by
    intro l
    by_cases h : l = m.X.letter i <;> simp [h]

/-- Collapse the new connecting edge to the original bouquet. -/
def baseOld : GraphDrop (m.baseVertex H) (fun _ : Fin m.letters × Bool => ()) :=
  collapsePair (m.baseVertex H) (.inr ()) (fun b => ⟨!b, Bool.not_not b⟩) m.oldBaseEdges

variable (hi : i ∈ H) (ho : m.X.opp i ∉ H)

include hi ho in
theorem pivot_ends :
    Function.Surjective (fun b : Bool => m.baseVertex H (.inl (m.X.letter i), b)) := by
  intro b
  cases b
  · refine ⟨!(m.X.direction i).2, ?_⟩
    change decide (m.X.opp i ∈ H) = false
    exact decide_eq_false ho
  · refine ⟨(m.X.direction i).2, ?_⟩
    simp [baseVertex, Diagram.letter, hi]

/-- Collapse the old pivot edge to the new bouquet. -/
def baseNew (hi : i ∈ H) (ho : m.X.opp i ∉ H) :
    GraphDrop (m.baseVertex H) (fun _ : Fin m.letters × Bool => ()) :=
  collapsePair (m.baseVertex H) (.inl (m.X.letter i))
    (m.pivot_ends i H hi ho) (m.newBaseEdges i)

theorem baseNew_matching : Set.InjOn (m.baseVertex H) {z | z.1 ∈ (m.baseNew i H hi ho).R} := by
  rintro ⟨e, b⟩ he ⟨f, c⟩ hf h
  change e = .inl (m.X.letter i) at he
  change f = .inl (m.X.letter i) at hf
  subst e f
  exact Prod.ext rfl (Finite.injective_iff_surjective.mpr (m.pivot_ends i H hi ho) h)

@[simp] theorem baseNew_mem_inl (l : Fin m.letters) :
    Sum.inl l ∈ (m.baseNew i H hi ho).R ↔ l = m.X.letter i :=
  ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩

@[simp] theorem baseNew_mem_inr (j : Unit) :
    Sum.inr j ∉ (m.baseNew i H hi ho).R := by
  change Sum.inr j ≠ (Sum.inl (m.X.letter i) : Fin m.letters ⊕ Unit)
  simp

end WhiteheadDirect.Model
