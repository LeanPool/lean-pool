/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PassiveOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ObserverSeparationStep
public import LeanPool.BurnsideX.Proof.Turns.ObserverOrderStep
public import LeanPool.BurnsideX.Proof.Turns.ObserverReserves

/-! # Preservation of the complete passive observer invariant -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every actual active-family face transports a passive observer with its
fixed marked core. Lower reserves, order and nonedge isolation are preserved.
There is no upper bound on the observer and no assumed transport existence. -/
theorem exists_observer_after_family_face {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {E : ι → ι → Prop} [DecidableRel E] (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
    {coreRoots : ι → FreeGroup (Fin m)} {A B : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    (hZero : ∀ i ∈ S, (S.filter (E i)).card = 0 → (occ i).2.1.length ≤ (n - 61) * lengths i)
    {d : ℕ} {core : List (Fin m × Bool)} {coreRoot : FreeGroup (Fin m)} {i j : ι}
    {observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {root : FreeGroup (Fin m)} {left right : List (Fin m × Bool)}
    (hO : RankTurnObserverHypotheses m n r E S d core coreRoot A occ j observer root left right)
    (hi : i ∈ S)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (nextOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (nextRoots : ι → FreeGroup (Fin m)) (nextLeft nextRight : ι → List (Fin m × Bool))
    (hnext : ∀ k ∈ S.erase i, RankTurnOccurrenceTransportHypotheses m n r E i k (lengths k) B
      (occ k) (roots k) (cores k) (leftCaps k) (rightCaps k)
      (nextOcc k) (nextRoots k) (nextLeft k) (nextRight k)) :
    ∃ newObserver : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ newRoot : FreeGroup (Fin m), ∃ newLeft newRight : List (Fin m × Bool),
      RankTurnObserverHypotheses m n r E (S.erase i) d core coreRoot B nextOcc j
        newObserver newRoot newLeft newRight ∧
      RankTurnOccurrenceTransportHypotheses m n r E i j d B observer root core left right
        newObserver newRoot newLeft newRight := by
  have hne : j ≠ i := fun heq => hO.inactive (heq.symm ▸ hi)
  have hdpos : 0 < d := by
    rw [← hO.period_length]
    exact List.length_pos_iff.mpr (fun hzero =>
      (root_properties_of_pow_mem_relators n r (by omega) hr root hO.relator).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hzero))
  have hlong : E i j → 47 * root.toWord.length ≤ observer.2.1.length := by
    intro hedge
    have hpos : 0 < (S.filter (E j)).card := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨hi, h.symmetric i j hedge⟩⟩
    rw [hO.period_length]
    exact (Nat.mul_le_mul_right d (by omega : 47 ≤ 16 + 31 * (S.filter (E j)).card)).trans hO.lower
  obtain ⟨K, hperiod⟩ := h.fractional i hi
  obtain ⟨J, hobsPeriod⟩ := hO.fractional
  obtain ⟨newObserver, newRoot, newLeft, newRight, ht⟩ :=
    exists_passive_occurrence_after_turn m n hm hn hbound r hr hprev E i j hne A B (roots i) root
      h.canonical (h.relator i hi) hO.relator (occ i).1 (occ i).2.1 (occ i).2.2
      observer.1 observer.2.1 observer.2.2 left core right K J d (h.maximal i hi) hO.maximal
      hperiod hobsPeriod (h.sixteen_periods hi) (h.upper_le_n_sub_fortysix hi)
      hO.period_length hdpos hO.core_decomposition hlong
      (fun hij => hO.order_left i hi hij) (fun hji => hO.order_right i hi hji)
      (fun hedge hij => hO.reserve_left i hi hedge hij)
      (fun hedge hji => hO.reserve_right i hi hedge hji)
      (fun hij hnot => hO.separated_left i hi hij hnot)
      (fun hji hnot => hO.separated_right i hi hji hnot) hB
  have hsepLeft : ∀ k ∈ S.erase i, k < j → ¬E k j →
      IsRankIsolatedToRight n r B (nextOcc k) newObserver := by
    intro k hk hkj hnot
    exact observer_right_nonedge_stays_isolated_after_turn m n hm hn hbound r hr hprev h hZero
      i k j hi (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      d core coreRoot observer root left right hO hkj hnot B hB (nextOcc k) newObserver
      (nextRoots k) newRoot (nextLeft k) (nextRight k) newLeft newRight ht (hnext k hk)
  have hsepRight : ∀ k ∈ S.erase i, j < k → ¬E j k →
      IsRankIsolatedToRight n r B newObserver (nextOcc k) := by
    intro k hk hjk hnot
    exact observer_left_nonedge_stays_isolated_after_turn m n hm hn hbound r hr hprev h hZero
      i j k hi (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      d core coreRoot observer root left right hO hjk hnot B hB newObserver (nextOcc k)
      newRoot (nextRoots k) newLeft newRight (nextLeft k) (nextRight k) ht (hnext k hk)
  have horder := observer_order_after_turn (by omega : 0 < n) hE h hO hi ht nextOcc
    (fun k hk => (hnext k hk).maximal)
    (fun k hk => ⟨fun hki => ((hnext k hk).before_context hki).1,
      fun hik => ((hnext k hk).after_context hik).1⟩) hsepLeft hsepRight
  have hreserves := observer_reserves_after_turn hE hO hi ht
  refine ⟨newObserver, newRoot, newLeft, newRight, {
    inactive := fun hj => hO.inactive (Finset.mem_of_mem_erase hj)
    maximal := ht.maximal
    relator := ht.relator
    fractional := ht.fractional
    period_length := ht.period_length
    core_relator := hO.core_relator
    core_period_length := hO.core_period_length
    core_fractional := hO.core_fractional
    core_long := hO.core_long
    core_decomposition := ht.core_decomposition
    lower := ?_
    order_left := horder.1
    order_right := horder.2
    separated_left := hsepLeft
    separated_right := ?_
    reserve_left := hreserves.1
    reserve_right := hreserves.2 }, ht⟩
  · by_cases hedge : E i j
    · exact observer_lower_after_interacting_step E S i j d observer.2.1.length
        newObserver.2.1.length
        hi (h.symmetric i j hedge) hO.lower ht.length_lower_change
    · have hiNot : i ∉ S.filter (E j) := fun hm => hedge (h.symmetric j i (Finset.mem_filter.mp
        hm).2)
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hiNot, (ht.noninteracting hedge).1]
      exact hO.lower
  · intro k hk hjk hnot
    exact hsepRight k hk hjk (fun hjk' => hnot (h.symmetric j k hjk'))

end BurnsideX.Proof
