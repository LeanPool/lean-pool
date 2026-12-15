/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface
public import LeanPool.BurnsideX.Proof.Turns.ProtectedCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.IsolatedTurns

/-! # Transporting one active family member through another member's turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every other active member has an actual transported maximal occurrence
with its fixed marked core. The context towards the outside and the reserve
at the opposite end stay unchanged. A nonedge leaves the occurrence word,
root and both reserves unchanged; every measure change is below 31 periods.
The output word B is fixed by the designated turn, so all witnesses here
refer to the same ambient word. -/
theorem exists_family_occurrence_after_turn {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i) (B : FreeGroup (Fin m))
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2)) :
    ∃ y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ b : FreeGroup (Fin m), ∃ P Q : List (Fin m × Bool),
      RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) B (occ j) (roots j)
        (cores j) (leftCaps j) (rightCaps j) y b P Q := by
  obtain ⟨K, hperiodI⟩ := h.fractional i hi
  obtain ⟨J, hperiodJ⟩ := h.fractional j hj
  have hloI := h.sixteen_periods hi
  have hhiI := h.upper_le_n_sub_fortysix hi
  have hhi30 : (occ i).2.1.length ≤ (n - 30) * (roots i).toWord.length :=
    hhiI.trans (Nat.mul_le_mul_right (roots i).toWord.length (by omega))
  have hdpos : 0 < lengths j := by
    rw [← h.period_length j hj]
    exact List.length_pos_iff.mpr (fun hzero =>
      (root_properties_of_pow_mem_relators n r (by omega) hr (roots j) (h.relator j hj)).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hzero))
  rcases lt_trichotomy i j with hij | heq | hji
  · by_cases hedge : E i j
    · obtain ⟨C, M, P, b, N, _, hC, hnew, hb, hblen, hperiod, _, hchange, hchange'⟩ :=
        exists_rank_turn_with_protected_right_neighbour_core m n hm hn hbound r hr hprev A
            (roots i) (roots j)
          h.canonical (h.relator i hi) (h.relator j hj) (occ i).1 (occ i).2.1 (occ i).2.2
          (occ j).1 (occ j).2.1 (occ j).2.2 (leftCaps j) (cores j) (rightCaps j) K J
          (h.maximal i hi) (h.maximal j hj) hperiodI hperiodJ hloI hhiI
          (h.fortyseven_periods_of_adj hi hj hedge) (h.ordered i hi j hj hij)
              (h.core_decomposition j hj)
          (by simpa only [h.period_length j hj] using h.reserve_left i hi j hj hedge hij)
      have hCB : C = B := hC.trans hB.symm
      rw [hCB] at hnew
      refine ⟨(M, P ++ cores j ++ rightCaps j, (occ j).2.2), b, P, rightCaps j,
        hnew, hb, ⟨N, hperiod⟩, hblen.trans (h.period_length j hj), rfl,
        (fun hji => False.elim (lt_asymm hij hji)), (fun _ => ⟨rfl, rfl⟩),
        (fun hnot => False.elim (hnot hedge)), ?_, ?_⟩
      · simpa only [h.period_length j hj] using hchange
      · simpa only [h.period_length j hj] using hchange'
    · obtain ⟨_, _, M, d, hd, hLj, hRi, hgap⟩ :=
        (isRankIsolatedToRight_iff n r A (occ i) (occ j)).mp (h.separated i hi j hj hij hedge)
      obtain ⟨C, M', _, hC, hnew⟩ := exists_isolated_turn_preserving_right m n hm hn hbound r hr
          hprev
        A (roots i) d h.canonical (h.relator i hi) hd (occ i).1 (occ i).2.1 M (occ j).2.1
            (occ j).2.2 K
        (by simpa only [hRi] using (show IsMaximalRankOccurrence n r A
          (occ i).1 (occ i).2.1 (occ i).2.2 from h.maximal i hi))
        (by simpa only [hLj] using (show IsMaximalRankOccurrence n r A
          (occ j).1 (occ j).2.1 (occ j).2.2 from h.maximal j hj)) hperiodI (by omega) hhi30 hgap
      have hCB : C = B := hC.trans (by simpa only [hRi] using hB.symm)
      rw [hCB] at hnew
      exact ⟨(M', (occ j).2.1, (occ j).2.2), roots j, leftCaps j, rightCaps j,
        hnew, h.relator j hj, ⟨J, hperiodJ⟩, h.period_length j hj, h.core_decomposition j hj,
        (fun hji => False.elim (lt_asymm hij hji)), (fun _ => ⟨rfl, rfl⟩),
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩), by dsimp only; omega, by dsimp only; omega⟩
  · exact False.elim (hne heq.symm)
  · by_cases hedge : E i j
    · obtain ⟨C, Q, T, N, _, hC, hnew, hperiod, _, hchange, hchange'⟩ :=
        exists_rank_turn_with_protected_left_neighbour_core m n hm hn hbound r hr hprev A
            (roots i) (roots j)
          h.canonical (h.relator i hi) (h.relator j hj) (occ i).1 (occ i).2.1 (occ i).2.2
          (occ j).1 (occ j).2.1 (occ j).2.2 (leftCaps j) (cores j) (rightCaps j) K J
          (h.maximal i hi) (h.maximal j hj) hperiodI hperiodJ hloI hhiI
          (h.fortyseven_periods_of_adj hi hj hedge) (h.ordered j hj i hi hji)
              (h.core_decomposition j hj)
          (by simpa only [h.period_length j hj] using h.reserve_right i hi j hj hedge hji)
      have hCB : C = B := hC.trans hB.symm
      rw [hCB] at hnew
      refine ⟨((occ j).1, leftCaps j ++ cores j ++ Q, T), roots j, leftCaps j, Q,
        hnew, h.relator j hj, ⟨N, hperiod⟩, h.period_length j hj, rfl,
        (fun _ => ⟨rfl, rfl⟩), (fun hij => False.elim (lt_asymm hji hij)),
        (fun hnot => False.elim (hnot hedge)), ?_, ?_⟩
      · simpa only [h.period_length j hj] using hchange
      · simpa only [h.period_length j hj] using hchange'
    · have hnot : ¬E j i := fun hji => hedge (h.symmetric j i hji)
      obtain ⟨_, _, M, d, hd, hLi, hRj, hgap⟩ :=
        (isRankIsolatedToRight_iff n r A (occ j) (occ i)).mp (h.separated j hj i hi hji hnot)
      obtain ⟨C, R', _, hC, hnew⟩ := exists_isolated_turn_preserving_left m n hm hn hbound r hr
          hprev
        A (roots i) d h.canonical (h.relator i hi) hd (occ j).1 (occ j).2.1 M (occ i).2.1
            (occ i).2.2 K
        (by simpa only [hRj, List.append_assoc] using (show IsMaximalRankOccurrence n r A
          (occ j).1 (occ j).2.1 (occ j).2.2 from h.maximal j hj))
        (by simpa only [hLi] using (show IsMaximalRankOccurrence n r A
          (occ i).1 (occ i).2.1 (occ i).2.2 from h.maximal i hi)) hperiodI (by omega) hhi30 hgap
      have hCB : C = B := hC.trans (by simpa only [hLi] using hB.symm)
      rw [hCB] at hnew
      exact ⟨((occ j).1, (occ j).2.1, R'), roots j, leftCaps j, rightCaps j,
        hnew, h.relator j hj, ⟨J, hperiodJ⟩, h.period_length j hj, h.core_decomposition j hj,
        (fun _ => ⟨rfl, rfl⟩), (fun hij => False.elim (lt_asymm hji hij)),
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩), by dsimp only; omega, by dsimp only; omega⟩

end BurnsideX.Proof
