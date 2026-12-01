/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ObserverInterface
public import LeanPool.BurnsideX.ART.Turns.CoverGraph
public import LeanPool.BurnsideX.Proof.Turns.IsolationFamilies

/-! # Initializing a passive observer among all other original labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A complete ordered family around a new complementary occurrence
supplies its nonedge isolation. Each missing edge has a surviving intermediate
label of at least 47 periods, so an actual fifteenth power separates them. -/
theorem observer_cover_graph_separation {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {E : ι → ι → Prop} [DecidableRel E] (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
    {coreRoots : ι → FreeGroup (Fin m)} {B : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots B occ roots leftCaps rightCaps)
    (j : ι) (hcovering : ∀ k, k ≠ j → k ∈ S)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r B observer.1 observer.2.1 observer.2.2)
    (hlong : ∀ k ∈ S, 47 * (roots k).toWord.length ≤ (occ k).2.1.length)
    (hleft : ∀ k ∈ S, k < j → (occ k).1.length < observer.1.length)
    (hright : ∀ k ∈ S, j < k → observer.1.length < (occ k).1.length) :
    (∀ k ∈ S, k < j → ¬E k j → IsRankIsolatedToRight n r B (occ k) observer) ∧
      (∀ k ∈ S, j < k → ¬E k j → IsRankIsolatedToRight n r B observer (occ k)) := by
  constructor
  · intro k hk hkj hnot
    have hnotCover : ¬k ⋖ j := fun he => hnot ((hE k j).mpr (Or.inl he))
    obtain ⟨l, hkl, hlj⟩ := (not_covBy_iff hkj).mp hnotCover
    have hl := hcovering l (ne_of_lt hlj)
    obtain ⟨K, hperiod⟩ := h.fractional l hl
    exact isRankIsolatedToRight_of_long_middle m n hm hn hbound r hr hprev B
      (occ k) (occ l) observer (h.maximal k hk) (h.maximal l hl) hmax (roots l) K
      (h.relator l hl) hperiod (hlong l hl) (h.ordered k hk l hl hkl) (hleft l hl hlj)
  · intro k hk hjk hnot
    have hnotCover : ¬j ⋖ k := fun he => hnot ((hE k j).mpr (Or.inr he))
    obtain ⟨l, hjl, hlk⟩ := (not_covBy_iff hjk).mp hnotCover
    have hl := hcovering l (ne_of_gt hjl)
    obtain ⟨K, hperiod⟩ := h.fractional l hl
    exact isRankIsolatedToRight_of_long_middle m n hm hn hbound r hr hprev B
      observer (occ l) (occ k) hmax (h.maximal l hl) (h.maximal k hk) (roots l) K
      (h.relator l hl) hperiod (hlong l hl) (hright l hl hjl) (h.ordered l hl k hk hlk)

/-- Once the actual complement and its position are constructed, its
two reserved ends and the complete surviving label family prove every
initial observer field. No isolation or observer-invariant existence is assumed. -/
theorem rank_turn_observer_of_complete_family {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {E : ι → ι → Prop} [DecidableRel E] (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
    {coreRoots : ι → FreeGroup (Fin m)} {B : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots B occ roots leftCaps rightCaps)
    (j : ι) (hnot : j ∉ S) (hcovering : ∀ k, k ≠ j → k ∈ S)
    (d : ℕ) (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m)) (left right : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r B observer.1 observer.2.1 observer.2.2)
    (hrel : root ^ n ∈ relators n r)
    (hperiod : ∃ K : ℕ, observer.2.1 <+: (List.replicate K root.toWord).flatten)
    (hrootlen : root.toWord.length = d)
    (hcoreRel : coreRoot ^ n ∈ relators n r) (hcoreLen : coreRoot.toWord.length = d)
    (hcorePeriod : ∃ K : ℕ, core <+: (List.replicate K coreRoot.toWord).flatten)
    (hcoreLong : 16 * d ≤ core.length) (hdecomp : observer.2.1 = left ++ core ++ right)
    (hleftReserve : 31 * d ≤ left.length) (hrightReserve : 31 * d ≤ right.length)
    (hlong : ∀ k ∈ S, 47 * (roots k).toWord.length ≤ (occ k).2.1.length)
    (hleft : ∀ k ∈ S, k < j → (occ k).1.length < observer.1.length)
    (hright : ∀ k ∈ S, j < k → observer.1.length < (occ k).1.length) :
    RankTurnObserverHypotheses m n r E S d core coreRoot B occ j observer root left right := by
  obtain ⟨hsepLeft, hsepRight⟩ := observer_cover_graph_separation m n hm hn hbound r hr hprev
    hE h j hcovering observer hmax hlong hleft hright
  have hdegree := (linear_order_cover_graph_bounds E hE S).2.2.2 j
  have hlen := congrArg List.length hdecomp
  simp only [List.length_append] at hlen
  have hcoeff : (16 + 31 * (S.filter (E j)).card) * d ≤ 78 * d :=
    Nat.mul_le_mul_right d (by omega)
  exact {
    inactive := hnot
    maximal := hmax
    relator := hrel
    fractional := hperiod
    period_length := hrootlen
    core_relator := hcoreRel
    core_period_length := hcoreLen
    core_fractional := hcorePeriod
    core_long := hcoreLong
    core_decomposition := hdecomp
    lower := hcoeff.trans (by omega)
    order_left := hleft
    order_right := hright
    separated_left := hsepLeft
    separated_right := hsepRight
    reserve_left := fun _ _ _ _ => hleftReserve
    reserve_right := fun _ _ _ _ => hrightReserve }

end BurnsideX.Proof
