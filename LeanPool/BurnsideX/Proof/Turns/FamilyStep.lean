/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.FamilySeparationStep
public import LeanPool.BurnsideX.Proof.Turns.FamilyOrderStep
public import LeanPool.BurnsideX.Proof.Turns.FamilyNeighbourUniqueness

/-! # Preservation of the complete marked finite-family invariant -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Turning an active member constructs a new family on the remaining
labels, with every old marked core retained and all invariants proved.
This is existence of the actual transport step, not a law assumed of an
opaque family implementation. Coherence between two step orders is separate. -/
theorem exists_rank_turn_family_step {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    (i : ι) (hi : i ∈ S) :
    ∃ B : FreeGroup (Fin m),
    ∃ nextOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ nextRoots : ι → FreeGroup (Fin m), ∃ nextLeft nextRight : ι → List (Fin m × Bool),
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
            (occ i).2.2) ∧
      RankTurnFamilyHypotheses m n r E (S.erase i) lengths cores coreRoots B nextOcc nextRoots
          nextLeft nextRight ∧
      ∀ j ∈ S.erase i, RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) B
        (occ j) (roots j) (cores j) (leftCaps j) (rightCaps j) (nextOcc j) (nextRoots j) (nextLeft
            j) (nextRight j) := by
  classical
  let B := rankCanonicalForm n (r - 1)
    (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk (occ i).2.2)
  have hpoint : ∀ j, ∃ y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ b : FreeGroup (Fin m), ∃ P Q : List (Fin m × Bool),
      (j ∈ S.erase i → RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) B
        (occ j) (roots j) (cores j) (leftCaps j) (rightCaps j) y b P Q) ∧
      (j ∉ S.erase i → y = ([], [], []) ∧ b = 1 ∧ P = [] ∧ Q = []) := by
    intro j
    by_cases hj : j ∈ S.erase i
    · obtain ⟨y, b, P, Q, ht⟩ := exists_family_occurrence_after_turn m n hm hn hbound r hr hprev h
        i j hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) B rfl
      exact ⟨y, b, P, Q, fun _ => ht, fun hnot => False.elim (hnot hj)⟩
    · exact ⟨([], [], []), 1, [], [], fun hyes => False.elim (hj hyes), fun _ => ⟨rfl, rfl, rfl,
        rfl⟩⟩
  choose nextOcc nextRoots nextLeft nextRight hchosen using hpoint
  have ht := fun j hj => (hchosen j).1 hj
  have hcontext : ∀ j ∈ S.erase i,
      (j < i → (nextOcc j).1 = (occ j).1) ∧ (i < j → (nextOcc j).2.2 = (occ j).2.2) := by
    intro j hj
    exact ⟨fun hji => ((ht j hj).before_context hji).1, fun hij => ((ht j hj).after_context hij).1⟩
  have hsep : ∀ j ∈ S.erase i, ∀ k ∈ S.erase i, j < k → ¬E j k →
      IsRankIsolatedToRight n r B (nextOcc j) (nextOcc k) := by
    intro j hj k hk hjk hnot
    exact family_nonedge_stays_isolated_after_turn m n hm hn hbound r hr hprev h i j k hi
      (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hj)
      (Finset.ne_of_mem_erase hk) hjk hnot B rfl (nextOcc j) (nextOcc k) (ht j hj).maximal
          (ht k hk).maximal
      (hcontext j hj).1 (hcontext j hj).2 (hcontext k hk).1 (hcontext k hk).2
  have hbounds : ∀ j ∈ S.erase i,
      (16 + 31 * ((S.erase i).filter (E j)).card) * lengths j ≤ (nextOcc j).2.1.length ∧
      (nextOcc j).2.1.length ≤ (n - (60 + 31 * ((S.erase i).filter (E j)).card)) * lengths j := by
    intro j hj
    have hjS := Finset.mem_of_mem_erase hj
    by_cases hedge : E i j
    · exact h.bounds_after_adjacent_step hbound hi hjS hedge (nextOcc j).2.1
        (ht j hj).length_lower_change (ht j hj).length_upper_change
    · have hnot : i ∉ S.filter (E j) := fun hmem => hedge (h.symmetric j i (Finset.mem_filter.mp
        hmem).2)
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hnot, ((ht j hj).noninteracting hedge).1]
      exact ⟨h.lower j hjS, h.upper j hjS⟩
  obtain ⟨K, hperiod⟩ := h.fractional i hi
  have hturn : IsRankTurn n r A B := (isRankTurn_iff n r A B).mpr
    ⟨h.canonical, (occ i).1, (occ i).2.1, (occ i).2.2, roots i, K,
      h.maximal i hi, h.relator i hi, hperiod, rfl⟩
  refine ⟨B, nextOcc, nextRoots, nextLeft, nextRight, hturn, rfl, ?_, ht⟩
  refine {
    canonical := hturn.mem_canonicalWords (hprev (r - 1) le_rfl)
    symmetric := h.symmetric
    irrefl := h.irrefl
    adjacent := ?_
    degree_bound := ?_
    maximal := fun j hj => (ht j hj).maximal
    relator := fun j hj => (ht j hj).relator
    fractional := fun j hj => (ht j hj).fractional
    period_length := fun j hj => (ht j hj).period_length
    ordered := family_order_preserved_after_turn h (by omega) i hi B nextOcc
      (fun j hj => (ht j hj).maximal) hcontext hsep
    separated := hsep
    lower := fun j hj => (hbounds j hj).1
    upper := fun j hj => (hbounds j hj).2
    core_relator := fun j hj => h.core_relator j (Finset.mem_of_mem_erase hj)
    core_period_length := fun j hj => h.core_period_length j (Finset.mem_of_mem_erase hj)
    core_fractional := fun j hj => h.core_fractional j (Finset.mem_of_mem_erase hj)
    core_long := fun j hj => h.core_long j (Finset.mem_of_mem_erase hj)
    core_decomposition := fun j hj => (ht j hj).core_decomposition
    reserve_left := ?_
    reserve_right := ?_
    inactive := fun j hj => (hchosen j).2 hj }
  · intro a ha b hb hab k hk hak hkb
    exact h.adjacent a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      k (Finset.mem_of_mem_erase hk) hak hkb
  · intro j hj
    exact (Finset.card_le_card (Finset.filter_subset_filter (E j) (Finset.erase_subset i S))).trans
      (h.degree_bound j (Finset.mem_of_mem_erase hj))
  · intro a ha j hj haj hajOrder
    have haS := Finset.mem_of_mem_erase ha
    have hjS := Finset.mem_of_mem_erase hj
    rcases lt_trichotomy j i with hji | hji | hij
    · rw [((ht j hj).before_context hji).2]
      exact h.reserve_left a haS j hjS haj hajOrder
    · exact False.elim (Finset.ne_of_mem_erase hj hji)
    · by_cases hedge : E i j
      · have hai := h.eq_of_left_neighbours haS hi hjS haj hedge hajOrder hij
        exact False.elim (Finset.ne_of_mem_erase ha hai)
      · rw [((ht j hj).noninteracting hedge).2.2.1]
        exact h.reserve_left a haS j hjS haj hajOrder
  · intro a ha j hj haj hja
    have haS := Finset.mem_of_mem_erase ha
    have hjS := Finset.mem_of_mem_erase hj
    rcases lt_trichotomy i j with hij | hij | hji
    · rw [((ht j hj).after_context hij).2]
      exact h.reserve_right a haS j hjS haj hja
    · exact False.elim (Finset.ne_of_mem_erase hj hij.symm)
    · by_cases hedge : E i j
      · have hai := h.eq_of_right_neighbours haS hi hjS haj hedge hja hji
        exact False.elim (Finset.ne_of_mem_erase ha hai)
      · rw [((ht j hj).noninteracting hedge).2.2.2]
        exact h.reserve_right a haS j hjS haj hja

end BurnsideX.Proof
