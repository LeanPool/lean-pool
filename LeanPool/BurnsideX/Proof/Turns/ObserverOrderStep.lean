/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ObserverInterface
public import LeanPool.BurnsideX.ART.Turns.CoverGraph
public import LeanPool.BurnsideX.Proof.Turns.OrderTransport

/-! # A passive observer keeps its place among the active labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The passive mark retains its label order. The only case requiring
geometry is a turn between the two labels; the consecutive graph makes
those labels a nonedge, whose proved isolation supplies the new order. -/
theorem observer_order_after_turn {ι : Type*} [LinearOrder ι]
    {m n r : ℕ} (hn : 0 < n) {E : ι → ι → Prop} [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
    {coreRoots : ι → FreeGroup (Fin m)} {A B : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    {d : ℕ} {core : List (Fin m × Bool)} {coreRoot : FreeGroup (Fin m)} {i j : ι}
    {observer newObserver : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {root newRoot : FreeGroup (Fin m)} {left right newLeft newRight : List (Fin m × Bool)}
    (hO : RankTurnObserverHypotheses m n r E S d core coreRoot A occ j observer root left right)
    (hi : i ∈ S)
    (ht : RankTurnOccurrenceTransportHypotheses m n r E i j d B observer root core left right
      newObserver newRoot newLeft newRight)
    (nextOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hmax : ∀ k ∈ S.erase i, IsMaximalRankOccurrence n r B (nextOcc k).1 (nextOcc k).2.1
        (nextOcc k).2.2)
    (hcontext : ∀ k ∈ S.erase i,
      (k < i → (nextOcc k).1 = (occ k).1) ∧ (i < k → (nextOcc k).2.2 = (occ k).2.2))
    (hsepLeft : ∀ k ∈ S.erase i, k < j → ¬E k j →
      IsRankIsolatedToRight n r B (nextOcc k) newObserver)
    (hsepRight : ∀ k ∈ S.erase i, j < k → ¬E j k →
      IsRankIsolatedToRight n r B newObserver (nextOcc k)) :
    (∀ k ∈ S.erase i, k < j → (nextOcc k).1.length < newObserver.1.length) ∧
      (∀ k ∈ S.erase i, j < k → newObserver.1.length < (nextOcc k).1.length) := by
  have hne : j ≠ i := fun heq => hO.inactive (heq.symm ▸ hi)
  have hgraph := (linear_order_cover_graph_bounds E hE S).2.2.1
  constructor
  · intro k hk hkj
    exact maximal_occurrence_order_of_outer_contexts hn i k j (Finset.ne_of_mem_erase hk) hne hkj
      A B (occ k) observer (nextOcc k) newObserver (h.maximal k (Finset.mem_of_mem_erase hk))
      hO.maximal (hmax k hk) ht.maximal (hO.order_left k (Finset.mem_of_mem_erase hk) hkj)
      (hcontext k hk).1 (fun hji => (ht.before_context hji).1)
      (hcontext k hk).2 (fun hij => (ht.after_context hij).1)
      (fun hki hij => hsepLeft k hk hkj (fun he => hgraph k j he i hki hij))
  · intro k hk hjk
    exact maximal_occurrence_order_of_outer_contexts hn i j k hne (Finset.ne_of_mem_erase hk) hjk
      A B observer (occ k) newObserver (nextOcc k) hO.maximal
      (h.maximal k (Finset.mem_of_mem_erase hk)) ht.maximal (hmax k hk)
      (hO.order_right k (Finset.mem_of_mem_erase hk) hjk)
      (fun hji => (ht.before_context hji).1) (hcontext k hk).1
      (fun hij => (ht.after_context hij).1) (hcontext k hk).2
      (fun hji hik => hsepRight k hk hjk (fun he => hgraph j k he i hji hik))

end BurnsideX.Proof
