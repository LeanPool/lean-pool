/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Components

/-!
# Mixed darts and parallel edges

For a fixed label a source edge has at most one end with that label.
Thus the number of new bigons is exactly the number of mixed darts.
-/

@[expose] public section

open Finset CyclicTowers.Counting

namespace WhiteheadDirect

variable {D A V E J P : Type*} (X : Diagram D A V E J P)

theorem opposite_ne (i : D) : X.opp i ≠ i := by
  intro he
  have hb := congrArg (fun x => (X.direction x).2) he
  simp [Diagram.opp] at hb

variable (consistent : ∀ (e : E) (b : Bool), X.label (e, !b) = X.opp (X.label (e, b)))

include consistent in
theorem label_end_unique {e : E} {b c : Bool} (he : X.label (e, b) = X.label (e, c)) :
    b = c := by
  rcases end_cases c b with h|h
  · exact h.symm
  · rw [← h,consistent] at he
    exact (opposite_ne X _ he).elim

variable [DecidableEq D]

variable [DecidableEq P] [Fintype E] [DecidableEq E]

/-- Edges requiring a parallel copy, indexed by source edges. -/
def mixedEdges (i : D) (S : Finset P) : Finset E :=
  (X.mixed i S).image Prod.fst

/-- Some position assigned this name is realized on the given edge. -/
def NeedsName (i : D) (S : Finset P) (e : E) : Prop :=
  ∃ b, X.label (e,b) = i ∧ ∃ p ∈ S, (e,b) ∈ X.flags i p

include consistent in
/-- Even if the two names were detected independently, consistency of
the two directed labels forces their witnessing ends to agree. -/
theorem mem_mixedEdges (i : D) (S : Finset P) (e : E) :
    e ∈ mixedEdges X i S ↔
      NeedsName X i S e ∧ NeedsName X i (X.occ (X.letter i) \ S) e := by
  constructor
  · intro he
    obtain ⟨⟨f,b⟩,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hi,left,right⟩ := (mem_filter.mp hf).2
    exact ⟨⟨b,hi,left⟩,⟨b,hi,right⟩⟩
  · rintro ⟨⟨b,hb,left⟩,⟨c,hc,right⟩⟩
    obtain rfl := label_end_unique X consistent (hb.trans hc.symm)
    exact mem_image.mpr ⟨(e,_),mem_filter.mpr ⟨mem_univ _,hb,left,right⟩,rfl⟩

include consistent in
theorem mixed_injective (i : D) (S : Finset P) :
    Set.InjOn Prod.fst (↑(X.mixed i S) : Set (E × Bool)) := by
  rintro ⟨e,b⟩ he ⟨f,c⟩ hf eq
  change e = f at eq
  subst f
  have labels := (mem_filter.mp he).2.1.trans (mem_filter.mp hf).2.1.symm
  exact Prod.ext rfl (label_end_unique X consistent labels)

/-- Index the edges with exactly one end in the chosen direction class by their selected endpoint
data. -/
noncomputable def mixedEquiv (i : D) (S : Finset P) :
    ↥(X.mixed i S) ≃ ↥(mixedEdges X i S) := by
  let f : ↥(X.mixed i S) → ↥(mixedEdges X i S) :=
    fun u => ⟨u.val.1,mem_image.mpr ⟨u.val,u.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v eq
    exact Subtype.ext (mixed_injective X consistent i S u.property v.property
      (congrArg Subtype.val eq))
  · rintro ⟨e,he⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact ⟨⟨u,hu⟩,rfl⟩

include consistent in
theorem mixed_card (i : D) (S : Finset P) :
    (mixedEdges X i S).card = (X.mixed i S).card :=
  card_image_of_injOn (mixed_injective X consistent i S)

end WhiteheadDirect
