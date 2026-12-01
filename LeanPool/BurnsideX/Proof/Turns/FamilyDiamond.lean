/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyWordDiamond
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceDiamond

/-! # The complete two-step marked-family diamond -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Both orders of two active turns give identical words and all remaining
marked-family data. Inactive entries are fixed by the invariant, so equality
also holds for the full proof-data functions rather than only their restrictions. -/
theorem rank_turn_family_two_step_diamond {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ occ₁ occ₂ occ₁₂ occ₂₁ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool)}
    {roots roots₁ roots₂ roots₁₂ roots₂₁ : ι → FreeGroup (Fin m)}
    {L R L₁ R₁ L₂ R₂ L₁₂ R₁₂ L₂₁ R₂₁ : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots L R)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (B₁ B₂ C₁ C₂ : FreeGroup (Fin m))
    (h₁₂ : RankTurnFamilyHypotheses m n r E ((S.erase i).erase j) lengths cores coreRoots C₁ occ₁₂
        roots₁₂ L₁₂ R₁₂)
    (h₂₁ : RankTurnFamilyHypotheses m n r E ((S.erase j).erase i) lengths cores coreRoots C₂ occ₂₁
        roots₂₁ L₂₁ R₂₁)
    (t₁ : ∀ k ∈ S.erase i, RankTurnOccurrenceTransportHypotheses m n r E i k (lengths k) B₁
      (occ k) (roots k) (cores k) (L k) (R k) (occ₁ k) (roots₁ k) (L₁ k) (R₁ k))
    (t₂ : ∀ k ∈ S.erase j, RankTurnOccurrenceTransportHypotheses m n r E j k (lengths k) B₂
      (occ k) (roots k) (cores k) (L k) (R k) (occ₂ k) (roots₂ k) (L₂ k) (R₂ k))
    (t₁₂ : ∀ k ∈ (S.erase i).erase j, RankTurnOccurrenceTransportHypotheses m n r E j k
        (lengths k) C₁
      (occ₁ k) (roots₁ k) (cores k) (L₁ k) (R₁ k) (occ₁₂ k) (roots₁₂ k) (L₁₂ k) (R₁₂ k))
    (t₂₁ : ∀ k ∈ (S.erase j).erase i, RankTurnOccurrenceTransportHypotheses m n r E i k
        (lengths k) C₂
      (occ₂ k) (roots₂ k) (cores k) (L₂ k) (R₂ k) (occ₂₁ k) (roots₂₁ k) (L₂₁ k) (R₂₁ k))
    (hB₁ : B₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (hB₂ : B₂ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ j).1 * (roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1 * FreeGroup.mk
          (occ j).2.2))
    (hC₁ : C₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ₁ j).1 * (roots₁ j ^ n)⁻¹ * FreeGroup.mk (occ₁ j).2.1 * FreeGroup.mk
          (occ₁ j).2.2))
    (hC₂ : C₂ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ₂ i).1 * (roots₂ i ^ n)⁻¹ * FreeGroup.mk (occ₂ i).2.1 * FreeGroup.mk
          (occ₂ i).2.2)) :
    C₁ = C₂ ∧ occ₁₂ = occ₂₁ ∧ roots₁₂ = roots₂₁ ∧ L₁₂ = L₂₁ ∧ R₁₂ = R₂₁ := by
  have hjiMem : j ∈ S.erase i := Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hj⟩
  have hijMem : i ∈ S.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
  have hwords : C₁ = C₂ := family_two_turn_words_commute m n hm hn hbound r hr hprev h i j hi hj hij
    B₁ B₂ C₁ C₂ (occ₁ j) (occ₂ i) (roots₁ j) (roots₂ i) (L₁ j) (R₁ j) (L₂ i) (R₂ i)
    (t₁ j hjiMem) (t₂ i hijMem) hB₁ hB₂ hC₁ hC₂
  rw [← hwords] at h₂₁ t₂₁
  have hdata : ∀ k, occ₁₂ k = occ₂₁ k ∧ roots₁₂ k = roots₂₁ k ∧ L₁₂ k = L₂₁ k ∧ R₁₂ k = R₂₁ k := by
    intro k
    by_cases hk : k ∈ (S.erase i).erase j
    · have hk' : k ∈ (S.erase j).erase i := by simpa only [Finset.erase_right_comm] using hk
      have hk₁ := Finset.mem_of_mem_erase hk
      have hk₂ := Finset.mem_of_mem_erase hk'
      have hkS := Finset.mem_of_mem_erase hk₁
      exact family_two_turn_occurrence_data_eq m n hm hn hbound r hr hprev h i j k hi hkS hij
        (Finset.ne_of_mem_erase hk₁) (Finset.ne_of_mem_erase hk) B₁ B₂ C₁
        (occ₁ k) (occ₂ k) (occ₂ i) (occ₁₂ k) (occ₂₁ k) (roots₁ k) (roots₂ k) (roots₂ i)
            (roots₁₂ k) (roots₂₁ k)
        (L₁ k) (R₁ k) (L₂ k) (R₂ k) (L₂ i) (R₂ i) (L₁₂ k) (R₁₂ k) (L₂₁ k) (R₂₁ k)
        (t₁ k hk₁) (t₂ k hk₂) (t₂ i hijMem) (t₁₂ k hk) (t₂₁ k hk') hB₁ (hwords.trans hC₂)
    · have hk' : k ∉ (S.erase j).erase i := by simpa only [Finset.erase_right_comm] using hk
      obtain ⟨ho₁, hb₁, hL₁, hR₁⟩ := h₁₂.inactive k hk
      obtain ⟨ho₂, hb₂, hL₂, hR₂⟩ := h₂₁.inactive k hk'
      exact ⟨ho₁.trans ho₂.symm, hb₁.trans hb₂.symm, hL₁.trans hL₂.symm, hR₁.trans hR₂.symm⟩
  exact ⟨hwords, funext (fun k => (hdata k).1), funext (fun k => (hdata k).2.1),
    funext (fun k => (hdata k).2.2.1), funext (fun k => (hdata k).2.2.2)⟩

end BurnsideX.Proof
