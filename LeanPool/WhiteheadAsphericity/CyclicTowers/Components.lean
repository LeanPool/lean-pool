/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Cut

/-!
# Components and the integrated combinatorial contradiction

We build the components from mathlib's `SimpleGraph.ConnectedComponent`.
No input component partition or input vertex order is required.
-/

@[expose] public section

open Finset CyclicTowers.Bipolar

namespace CyclicTowers.Counting.Diagram

variable {D A V E J P : Type*} (X : Diagram D A V E J P)

theorem same_or_opposite {i j : D} (he : X.letter i = X.letter j) :
    i = j ∨ i = X.opp j := by
  rcases end_cases (X.direction j).2 (X.direction i).2 with h|h
  · exact .inl (X.direction.injective (Prod.ext he h.symm))
  · right
    apply X.direction.injective
    rw [opp,Equiv.apply_symm_apply]
    exact Prod.ext he h.symm

/-- Transitivity of the successor on each nonempty word supplies
predecessors without assuming that all occurrence types are finite. -/
theorem predecessor (W : X.CyclicWords) (p : P) : ∃ q, W.next q = p := by
  obtain ⟨n,hn⟩ := W.cyclic (W.next p) p (W.same p)
  refine ⟨W.next^[n] p, ?_⟩
  rw [← Function.iterate_succ_apply' W.next n p, Function.iterate_succ_apply, hn]

/-- At the two positions of a turn, the opposite end of the incoming edge
sees the outgoing direction (`W.turn`), and the reverse reading sees the
opposite end of the incoming edge (`back`). This proves symmetry of Adj. -/
theorem adj_symmetric (W : X.CyclicWords)
    (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (d : ℕ) {i j : D} (h : X.Adj d i j) : X.Adj d j i := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨ho,hk⟩ := mem_filter.mp hp
  rcases X.same_or_opposite ((W.occurs _ _).mp ho).symm with h|h
  · subst i
    obtain ⟨q,rfl⟩ := X.predecessor W p
    rw [back q]
    rw [W.same] at hk
    exact ⟨q,mem_filter.mpr ⟨(W.occurs _ _).mpr (X.letter_opp _).symm,hk⟩, W.turn _⟩
  · subst i
    rw [W.turn]
    exact ⟨W.next p,mem_filter.mpr ⟨(W.occurs _ _).mpr rfl,by rw [W.same]; exact hk⟩,back p⟩

/-- The adjacency relation on directions determined by consecutive letters in the cyclic words. -/
def turnGraph (W : X.CyclicWords)
    (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (T : X.Turns) (d : ℕ) : SimpleGraph D where
  Adj := X.Adj d
  symm := ⟨fun _ _ h => X.adj_symmetric W back d h⟩
  loopless := by
    constructor
    intro i h
    obtain ⟨p,hp,he⟩ := h
    exact T.reduced _ _ (mem_filter.mp hp).1 he

variable [Fintype D]

noncomputable section

/-- The vertex set of a mathlib connected component. -/
def block (G : SimpleGraph D) (x : D) : Finset D :=
  open scoped Classical in
  univ.filter fun y => G.connectedComponentMk y = G.connectedComponentMk x

theorem mem_block {G : SimpleGraph D} {x y : D} :
    y ∈ block G x ↔ G.connectedComponentMk y = G.connectedComponentMk x := by
  classical
  simp [block]

theorem block_closed {G : SimpleGraph D} {x i j : D} (hi : i ∈ block G x) (h : G.Adj i j) :
    j ∈ block G x :=
  mem_block.mpr ((SimpleGraph.ConnectedComponent.eq.mpr h.reachable.symm).trans
    (mem_block.mp hi))

theorem block_used {G : SimpleGraph D} {x i : D} (hx : ∃ y, G.Adj x y)
    (hi : i ∈ block G x) : ∃ j, G.Adj i j := by
  have hr := SimpleGraph.ConnectedComponent.eq.mp (mem_block.mp hi).symm
  have hg := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hr
  clear hi hr
  induction hg with
  | refl => exact hx
  | tail _ h _ => exact ⟨_,h.symm⟩

theorem block_connected (G : SimpleGraph D) (x : D) : Connected G.Adj (block G x) := by
  intro S hs ne closed y hy
  obtain ⟨i,hi⟩ := ne
  have hr := SimpleGraph.ConnectedComponent.eq.mp
    ((mem_block.mp (hs hi)).trans (mem_block.mp hy).symm)
  have hg := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hr
  clear hy hr
  induction hg with
  | refl => exact hi
  | tail _ h ih => exact closed _ ih _ (block_closed (hs ih) h) h

variable [DecidableEq D]

/-- Components consisting of directions actually used at this level. In
particular, isolated directions at lower multiplicities do not enter. -/
def blocks (G : SimpleGraph D) : Finset (Finset D) :=
  open scoped Classical in
  (univ.filter fun x => ∃ y, G.Adj x y).image (block G)

theorem turn_components (W : X.CyclicWords)
    (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (T : X.Turns) (d : ℕ) :
    X.TurnComponents d (blocks (X.turnGraph W back T d)) := by
  classical
  let G := X.turnGraph W back T d
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro C hC
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    exact ⟨x,mem_block.mpr rfl⟩
  · intro C hC B hB hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    obtain ⟨y,_,rfl⟩ := mem_image.mp hB
    apply disjoint_left.mpr
    intro i hi hj
    have he := (mem_block.mp hi).symm.trans (mem_block.mp hj)
    apply hne
    ext z
    rw [mem_block,mem_block,he]
  · intro i j h
    exact ⟨block G i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨j,h⟩⟩,rfl⟩,
      mem_block.mpr rfl⟩
  · intro C hC i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
    exact block_used (mem_filter.mp hx).2 hi
  · intro C hC i hi j hij
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    exact block_closed hi hij
  · exact fun _ _ h => X.adj_symmetric W back d h
  · intro C hC
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    exact block_connected G x

variable [DecidableEq A] [Fintype J] [DecidableEq P]
  [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq A] [Fintype D] in
/-- From two complexity comparisons and the exclusion of
balanced supports to the Euler contradiction. All component and order data
are constructed within the proof. -/
theorem counting_contradiction [Finite D] (W : X.CyclicWords)
    (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (T : X.Turns) {M : ℕ} (bound : ∀ j, X.k j ≤ M)
    (nb : X.NoBalanced) (move : X.NoReducingPartition M) (split : X.NoImprovingSplit M)
    (euler : X.usedEdges.card < X.usedVertices.card + (∑ j, X.k j)) : False := by
  classical
  let := Fintype.ofFinite D
  let cs := fun d => blocks (X.turnGraph W back T d)
  have H : ∀ d ∈ Icc 1 M, X.TurnComponents d (cs d) :=
    fun d _ => X.turn_components W back T d
  have data : X.CountingData M cs := ⟨T,bound,nb,
    fun d hd => X.opposite_components move hd (H d hd), split⟩
  exact X.no_counterexample W data (common_order (X.turnFamily move H)) euler

end

end CyclicTowers.Counting.Diagram
