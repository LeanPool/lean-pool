/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyTransportUniqueness
public import LeanPool.BurnsideX.Proof.Turns.MarkedCuts

/-! # The passive marked cut agrees between two active turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- For i<k<j, the two active turn orders transport a passive observer's
fixed mark to the same position. The observer need not be an active family
member and has no upper length bound. IH 9 identifies the marked prefixes. -/
theorem passive_marked_cut_eq_of_straddling_turns {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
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
    (i j k : ι) (hi : i ∈ S) (hik : i < k) (hkj : k < j)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoot : FreeGroup (Fin m)) (core oldLeft oldRight : List (Fin m × Bool)) (d : ℕ)
    (hmaxObserver : IsMaximalRankOccurrence n r A observer.1 observer.2.1 observer.2.2)
    (hobserverCore : observer.2.1 = oldLeft ++ core ++ oldRight)
    (B₁ B₂ C : FreeGroup (Fin m))
    (y₁ y₂ yi z₁ z₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (b₁ b₂ bi c₁ c₂ : FreeGroup (Fin m))
    (P₁ Q₁ P₂ Q₂ Pi Qi U₁ V₁ U₂ V₂ : List (Fin m × Bool))
    (hy₁ : RankTurnOccurrenceTransportHypotheses m n r E i k d B₁
      observer observerRoot core oldLeft oldRight y₁ b₁ P₁ Q₁)
    (hy₂ : RankTurnOccurrenceTransportHypotheses m n r E j k d B₂
      observer observerRoot core oldLeft oldRight y₂ b₂ P₂ Q₂)
    (hyi : RankTurnOccurrenceTransportHypotheses m n r E j i (lengths i) B₂
      (occ i) (roots i) (cores i) (leftCaps i) (rightCaps i) yi bi Pi Qi)
    (hz₁ : RankTurnOccurrenceTransportHypotheses m n r E j k d C
      y₁ b₁ core P₁ Q₁ z₁ c₁ U₁ V₁)
    (hz₂ : RankTurnOccurrenceTransportHypotheses m n r E i k d C
      y₂ b₂ core P₂ Q₂ z₂ c₂ U₂ V₂)
    (hB₁ : B₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (hC : C = rankCanonicalForm n (r - 1)
      (FreeGroup.mk yi.1 * (bi ^ n)⁻¹ * FreeGroup.mk yi.2.1 * FreeGroup.mk yi.2.2)) :
    z₁.1 ++ U₁ = z₂.1 ++ U₂ := by
  have hij := lt_trans hik hkj
  let H := FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * (FreeGroup.mk (occ i).1)⁻¹
  have hbi : bi = roots i := hyi.root_eq_of_before (by omega) hr hij (h.relator i hi)
    (h.fractional i hi) (h.core_decomposition i hi) (h.period_length i hi) (h.core_long i hi)
  have hAfactor : A = FreeGroup.mk (occ i).1 * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
      (occ i).2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      (((isMaximalRankOccurrence_iff n r A (occ i).1 (occ i).2.1 (occ i).2.2).mp (h.maximal i
          hi)).2.1)
  have hB₂factor : B₂ = FreeGroup.mk (occ i).1 * FreeGroup.mk yi.2.1 * FreeGroup.mk yi.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, (hyi.before_context hij).1] using
        congrArg FreeGroup.mk
      (((isMaximalRankOccurrence_iff n r B₂ yi.1 yi.2.1 yi.2.2).mp hyi.maximal).2.1)
  have hnormal₁ : B₁ = rankCanonicalForm n (r - 1) (H * A) := by
    rw [hB₁]
    congr 1
    simp only [H, hAfactor, mul_assoc, inv_mul_cancel_left]
  have hnormal₂ : C = rankCanonicalForm n (r - 1) (H * B₂) := by
    rw [hC, (hyi.before_context hij).1, hbi]
    congr 1
    simp only [H, hB₂factor, mul_assoc, inv_mul_cancel_left]
  have hCcan : C ∈ canonicalWords n (r - 1) := by
    rw [hC]
    exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  have hAword : A.toWord = (observer.1 ++ oldLeft) ++ core ++ (oldRight ++ observer.2.2) := by
    simpa only [hobserverCore, List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r A observer.1 observer.2.1 observer.2.2).mp
          hmaxObserver).2.1)
  have hB₁word : B₁.toWord = (y₁.1 ++ P₁) ++ core ++ (oldRight ++ observer.2.2) := by
    simpa only [hy₁.core_decomposition, (hy₁.after_context hik).1, (hy₁.after_context hik).2,
        List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r B₁ y₁.1 y₁.2.1 y₁.2.2).mp hy₁.maximal).2.1)
  have hB₂word : B₂.toWord = (observer.1 ++ oldLeft) ++ core ++ (Q₂ ++ y₂.2.2) := by
    simpa only [hy₂.core_decomposition, (hy₂.before_context hkj).1, (hy₂.before_context hkj).2,
        List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r B₂ y₂.1 y₂.2.1 y₂.2.2).mp hy₂.maximal).2.1)
  have hC₁word : C.toWord = (y₁.1 ++ P₁) ++ core ++ (V₁ ++ z₁.2.2) := by
    simpa only [hz₁.core_decomposition, (hz₁.before_context hkj).1, (hz₁.before_context hkj).2,
        List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r C z₁.1 z₁.2.1 z₁.2.2).mp hz₁.maximal).2.1)
  have hC₂word : C.toWord = (z₂.1 ++ U₂) ++ core ++ (Q₂ ++ y₂.2.2) := by
    simpa only [hz₂.core_decomposition, (hz₂.after_context hik).1, (hz₂.after_context hik).2,
        List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r C z₂.1 z₂.2.1 z₂.2.2).mp hz₂.maximal).2.1)
  obtain ⟨hmark, _⟩ := marked_cut_eq_of_commuting_contexts (hprev (r - 1) le_rfl)
    A B₁ B₂ C H hCcan (observer.1 ++ oldLeft) (core ++ (oldRight ++ observer.2.2))
      (y₁.1 ++ P₁) (core ++ (V₁ ++ z₁.2.2)) (z₂.1 ++ U₂) (core ++ (Q₂ ++ y₂.2.2))
      (by simpa only [List.append_assoc] using hAword)
      (by simpa only [List.append_assoc] using hB₁word)
      (by simpa only [List.append_assoc] using hB₂word)
      (by simpa only [List.append_assoc] using hC₁word)
      (by simpa only [List.append_assoc] using hC₂word) hnormal₁ hnormal₂
  simpa only [(hz₁.before_context hkj).1, (hz₁.before_context hkj).2] using hmark

end BurnsideX.Proof
