/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotExpandData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceGlue

/-!
# The two vertices of the expanded target graph

The label of each old oriented edge determines which side contains its
initial vertex. A connecting edge goes from the complementary side to
the chosen side. Projection of the expanded source vertices to the side
coordinate is therefore compatible with all the labelled edges.
-/

@[expose] public section

open CyclicTowers.Counting
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u v

variable (m : Model.{u}) (H : Finset (Fin m.dirs))

/-- Assign an expanded base-graph flag to one of the two sides of the cut. -/
def baseVertex : (Fin m.letters ⊕ Unit) × Bool → Bool
  | (.inl l, b) => decide (m.X.direction.symm (l, b) ∈ H)
  | (.inr (), b) => !b

theorem baseVertex_label (a : (Fin m.edges ⊕ Fin m.vertices) × Bool) :
    m.baseVertex H (m.expandLabel a) = (m.expandVertex H a).2 := by
  rcases a with ⟨e|i, b⟩
  · simp [baseVertex, expandLabel, expandVertex, Diagram.letter]
  · rfl

theorem baseLabel_reverse (a : (Fin m.edges ⊕ Fin m.vertices) × Bool) :
    m.expandLabel (reverseEnd a) = reverseEnd (m.expandLabel a) := by
  rcases a with ⟨e|i, b⟩
  · simp [expandLabel, reverseEnd, m.disks.consistent, Diagram.letter, Diagram.opp]
  · rfl

theorem expandedGraph
    (S : GraphSpace.{u} (Fin m.vertices × Bool) (Fin m.edges ⊕ Fin m.vertices) (m.expandVertex H))
    (T : GraphSpace.{v} Bool (Fin m.letters ⊕ Unit) (m.baseVertex H)) :
    ∃ f : C(S.space, T.space),
      (∀ a, f (S.point a) = T.point a.2) ∧
      ∀ (a : (Fin m.edges ⊕ Fin m.vertices) × Bool) (t : I),
        f (S.path a.1 (if a.2 then t else σ t)) =
        T.path (m.expandLabel a).1 (if (m.expandLabel a).2 then t else σ t) := by
  let follow (a : (Fin m.edges ⊕ Fin m.vertices) × Bool) (t : I) :=
    T.path (m.expandLabel a).1 (if (m.expandLabel a).2 then t else σ t)
  have first (a) : follow a 0 = T.point (m.expandVertex H a).2 := by
    rw [← m.baseVertex_label]
    unfold follow
    generalize m.expandLabel a = q
    rcases q with ⟨e, _|_⟩ <;> simp [T.zero, T.one]
  have rev (e) (t : I) : follow (e, true) (σ t) = follow (e, false) t := by
    have h : m.expandLabel (e, false) = reverseEnd (m.expandLabel (e, true)) :=
      m.baseLabel_reverse (e, true)
    unfold follow
    rw [h]
    cases he : (m.expandLabel (e, true)).2 <;> simp [reverseEnd, he]
  let d (e : Fin m.edges ⊕ Fin m.vertices) : C(I, T.space) :=
    ⟨follow (e, true), by
      unfold follow
      by_cases h : (m.expandLabel (e, true)).2 = true
      · simp only [ite_eq_left h]
        exact (T.path _).continuous
      · simp only [ite_eq_right h]
        exact (T.path _).continuous.comp unitInterval.continuous_symm⟩
  have last (e) : d e 1 = T.point (m.expandVertex H (e, false)).2 := by
    change follow (e, true) 1 = _
    rw [← unitInterval.symm_zero, rev, first]
  obtain ⟨f, hv, hd⟩ := S.glue (fun a => T.point a.2) d (fun e => first (e, true)) last
  refine ⟨f, hv, ?_⟩
  rintro ⟨e, _|_⟩ t
  · exact (hd e (σ t)).trans (rev e t)
  · exact hd e t

end WhiteheadDirect.Model
