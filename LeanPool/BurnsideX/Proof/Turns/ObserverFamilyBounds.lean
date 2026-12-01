/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ObserverInterface
public import LeanPool.BurnsideX.ART.Turns.FiniteLocality
public import LeanPool.BurnsideX.ART.Turns.FiniteCornerChanges
public import LeanPool.BurnsideX.ART.Turns.CoverGraph

/-! # Locality and the strict 62-period diameter of complementary profiles -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {ι : Type*} [LinearOrder ι] {m n r : ℕ} {E : ι → ι → Prop}
  (S : Finset ι) (j : ι) (d : ℕ) (core : List (Fin m × Bool))
  (words : Finset ι → FreeGroup (Fin m))
  (observerOcc : Finset ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
  (observerRoots : Finset ι → FreeGroup (Fin m))
  (observerLeft observerRight : Finset ι → List (Fin m × Bool))
  (hface : ∀ T ⊆ S, ∀ i ∈ S \ T, RankTurnOccurrenceTransportHypotheses m n r E i j d
    (words (insert i T)) (observerOcc T) (observerRoots T) core (observerLeft T) (observerRight T)
    (observerOcc (insert i T)) (observerRoots (insert i T))
    (observerLeft (insert i T)) (observerRight (insert i T)))

include hface

/-- The complementary profile's word, root and core reserves depend only
on choices among its original interacting neighbours. Absolute positions in
different ambient words are not identified. -/
theorem observer_family_side_locality [DecidableRel E] (hsym : ∀ i k, E i k → E k i)
    (T : Finset ι) (hT : T ⊆ S) :
    (observerOcc T).2.1 = (observerOcc (T.filter (E j))).2.1 ∧
      observerRoots T = observerRoots (T.filter (E j)) ∧
      observerLeft T = observerLeft (T.filter (E j)) ∧
      observerRight T = observerRight (T.filter (E j)) := by
  classical
  let value := fun U => ((observerOcc U).2.1, observerRoots U, observerLeft U, observerRight U)
  have hlocal : ∀ U ⊆ S, ∀ i ∈ S \ U, ¬E j i → value (insert i U) = value U := by
    intro U hU i hi hnot
    obtain ⟨hword, hroot, hleft, hright⟩ :=
      (hface U hU i hi).noninteracting (fun hij => hnot (hsym i j hij))
    exact Prod.ext hword (Prod.ext hroot (Prod.ext hleft hright))
  have heq := finite_subset_locality (E j) S value hlocal T hT
  exact ⟨congrArg (fun q => q.1) heq, congrArg (fun q => q.2.1) heq,
    congrArg (fun q => q.2.2.1) heq, congrArg (fun q => q.2.2.2) heq⟩

/-- Two choices of neighbours change a coherently transported complementary
side by strictly fewer than 62 periods. Each differing neighbour is charged
once, including when both configurations differ from the initial one. -/
theorem observer_family_side_diameter (hE : ∀ i k, E i k ↔ i ⋖ k ∨ k ⋖ i) (hd : 0 < d)
    (T U : Finset ι) (hT : T ⊆ S) (hU : U ⊆ S) :
    (observerOcc T).2.1.length < (observerOcc U).2.1.length + 62 * d ∧
      (observerOcc U).2.1.length < (observerOcc T).2.1.length + 62 * d := by
  classical
  obtain ⟨hsym, _, _, hdegree⟩ := linear_order_cover_graph_bounds E hE S
  have hlocal : ∀ V ⊆ S, ∀ i ∈ S \ V,
      (¬E j i → (observerOcc (insert i V)).2.1 = (observerOcc V).2.1) ∧
      (observerOcc V).2.1.length < (observerOcc (insert i V)).2.1.length + 31 * d ∧
      (observerOcc (insert i V)).2.1.length < (observerOcc V).2.1.length + 31 * d := by
    intro V hV i hi
    have ht := hface V hV i hi
    exact ⟨fun hnot => (ht.noninteracting (fun hij => hnot (hsym i j hij))).1,
      ht.length_lower_change, ht.length_upper_change⟩
  rcases finite_corner_word_change_bound (E j) S (fun V => (observerOcc V).2.1) d
      hlocal (hdegree j) T U hT hU with heq | hbounds
  · rw [heq]
    constructor <;> omega
  · exact hbounds

end

end BurnsideX.Proof
