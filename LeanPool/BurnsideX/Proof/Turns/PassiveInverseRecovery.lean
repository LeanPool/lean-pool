/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SuffixPhaseGeneral
public import LeanPool.BurnsideX.Proof.Turns.FamilyTransportUniqueness
public import LeanPool.BurnsideX.Proof.Turns.OverlapCommutation

/-! # Transport preserves the exact inverse output of a passive side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Transporting an actual inverse side across an active face keeps its
inverse output equal to the corresponding original active turn. Endpoint
phase compatibility is proved on retained long suffixes, so the passive
occurrence needs no upper bound or active-family membership. -/
theorem passive_inverse_recovery_after_turn {ι : Type*} [LinearOrder ι]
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
    (i j : ι) (hi : i ∈ S) (hne : j ≠ i) (B C D : FreeGroup (Fin m))
    (Y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (bi : FreeGroup (Fin m)) (Pi Qi : List (Fin m × Bool))
    (htTarget : RankTurnOccurrenceTransportHypotheses m n r E j i (lengths i) B
      (occ i) (roots i) (cores i) (leftCaps i) (rightCaps i) Y bi Pi Qi)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (b : FreeGroup (Fin m)) (core P Q : List (Fin m × Bool)) (d : ℕ)
    (hmaxObserver : IsMaximalRankOccurrence n r B observer.1 observer.2.1 observer.2.2)
    (hb : b ^ n ∈ relators n r)
    (hperiodObserver : ∃ K : ℕ, observer.2.1 <+: (List.replicate K b.toWord).flatten)
    (hobserverLength : b.toWord.length = d)
    (hobserverCore : observer.2.1 = P ++ core ++ Q) (hcoreLong : 16 * d ≤ core.length)
    (Z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (c : FreeGroup (Fin m)) (U V : List (Fin m × Bool))
    (htObs : RankTurnOccurrenceTransportHypotheses m n r E i j d C
      observer b core P Q Z c U V)
    (hInv : A = rankCanonicalForm n (r - 1)
      (FreeGroup.mk observer.1 * (b ^ n)⁻¹ * FreeGroup.mk observer.2.1 * FreeGroup.mk observer.2.2))
    (hC : C = rankCanonicalForm n (r - 1)
      (FreeGroup.mk Y.1 * (bi ^ n)⁻¹ * FreeGroup.mk Y.2.1 * FreeGroup.mk Y.2.2))
    (hD : D = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2)) :
    D = rankCanonicalForm n (r - 1)
      (FreeGroup.mk Z.1 * (c ^ n)⁻¹ * FreeGroup.mk Z.2.1 * FreeGroup.mk Z.2.2) ∧
      IsRankTurn n r C D := by
  have hBactive : B = FreeGroup.mk Y.1 * FreeGroup.mk Y.2.1 * FreeGroup.mk Y.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r B Y.1 Y.2.1 Y.2.2).mp htTarget.maximal).2.1
  have hBobserver : B = FreeGroup.mk observer.1 * FreeGroup.mk observer.2.1 * FreeGroup.mk
      observer.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r B observer.1 observer.2.1 observer.2.2).mp hmaxObserver).2.1
  have hAactive : A = FreeGroup.mk (occ i).1 * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
      (occ i).2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r A (occ i).1 (occ i).2.1 (occ i).2.2).mp (h.maximal i
          hi)).2.1
  have hCobserver : C = FreeGroup.mk Z.1 * FreeGroup.mk Z.2.1 * FreeGroup.mk Z.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r C Z.1 Z.2.1 Z.2.2).mp htObs.maximal).2.1
  have hrecovery : D = rankCanonicalForm n (r - 1)
      (FreeGroup.mk Z.1 * (c ^ n)⁻¹ * FreeGroup.mk Z.2.1 * FreeGroup.mk Z.2.2) := by
    rcases lt_trichotomy i j with hij | heq | hji
    · have hbi : bi = roots i := htTarget.root_eq_of_before (by omega) hr hij (h.relator i hi)
        (h.fractional i hi) (h.core_decomposition i hi) (h.period_length i hi) (h.core_long i hi)
      obtain ⟨K, hOldPeriod⟩ := hperiodObserver
      obtain ⟨J, hNewPeriod⟩ := htObs.fractional
      have hxOld : core ++ Q <:+ observer.2.1 :=
        ⟨P, by simpa only [List.append_assoc] using hobserverCore.symm⟩
      have hxNew : core ++ Q <:+ Z.2.1 :=
        ⟨U, by simpa only [(htObs.after_context hij).2, List.append_assoc] using
            htObs.core_decomposition.symm⟩
      have hphase := conjugated_rank_powers_eq_of_common_long_suffix m n hm hn hbound r hr hprev
        b c hb htObs.relator observer.2.1 Z.2.1 (core ++ Q) K J hOldPeriod hNewPeriod hxOld hxNew
          (by rw [hobserverLength, List.length_append]; omega) n
      have hPword : C = FreeGroup.mk Z.1 * FreeGroup.mk Z.2.1 * FreeGroup.mk observer.2.2 := by
        simpa only [(htObs.after_context hij).1] using hCobserver
      have hQword : A = FreeGroup.mk Y.1 * FreeGroup.mk (occ i).2.1 * FreeGroup.mk (occ i).2.2 := by
        simpa only [(htTarget.before_context hij).1] using hAactive
      have hcomm := canonicalForm_commutes_of_endpoint_correspondence (hprev (r - 1) le_rfl)
        B (FreeGroup.mk Y.1) (FreeGroup.mk Y.2.1) (FreeGroup.mk Y.2.2)
        (FreeGroup.mk observer.1) (FreeGroup.mk observer.2.1) (FreeGroup.mk observer.2.2)
        C A (FreeGroup.mk Z.1) (FreeGroup.mk (occ i).2.1) (FreeGroup.mk (occ i).2.2)
        (FreeGroup.mk Z.2.1) (bi ^ n) (b ^ n) (c ^ n)
        hBactive hBobserver hC hInv hPword hQword hphase.symm
      have hD' : D = rankCanonicalForm n (r - 1)
          (FreeGroup.mk Y.1 * (bi ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
              (occ i).2.2) := by
        simpa only [(htTarget.before_context hij).1, hbi] using hD
      rw [(htObs.after_context hij).1]
      exact hD'.trans hcomm.symm
    · exact False.elim (hne heq.symm)
    · have hc : c = b := htObs.root_eq_of_before (by omega) hr hji hb hperiodObserver
        hobserverCore hobserverLength hcoreLong
      obtain ⟨K, hOldPeriod⟩ := h.fractional i hi
      obtain ⟨J, hNewPeriod⟩ := htTarget.fractional
      have hxOld : cores i ++ rightCaps i <:+ (occ i).2.1 :=
        ⟨leftCaps i, by simpa only [List.append_assoc] using (h.core_decomposition i hi).symm⟩
      have hxNew : cores i ++ rightCaps i <:+ Y.2.1 :=
        ⟨Pi, by simpa only [(htTarget.after_context hji).2, List.append_assoc] using
            htTarget.core_decomposition.symm⟩
      have hphase := conjugated_rank_powers_eq_of_common_long_suffix m n hm hn hbound r hr hprev
        (roots i) bi (h.relator i hi) htTarget.relator (occ i).2.1 Y.2.1 (cores i ++ rightCaps i)
          K J hOldPeriod hNewPeriod hxOld hxNew
          (by rw [h.period_length i hi, List.length_append]; have := h.core_long i hi; omega) n
      have hPword : A = FreeGroup.mk (occ i).1 * FreeGroup.mk (occ i).2.1 * FreeGroup.mk Y.2.2 := by
        simpa only [(htTarget.after_context hji).1] using hAactive
      have hQword : C = FreeGroup.mk observer.1 * FreeGroup.mk Z.2.1 * FreeGroup.mk Z.2.2 := by
        simpa only [(htObs.before_context hji).1] using hCobserver
      have hcomm := canonicalForm_commutes_of_endpoint_correspondence (hprev (r - 1) le_rfl)
        B (FreeGroup.mk observer.1) (FreeGroup.mk observer.2.1) (FreeGroup.mk observer.2.2)
        (FreeGroup.mk Y.1) (FreeGroup.mk Y.2.1) (FreeGroup.mk Y.2.2)
        A C (FreeGroup.mk (occ i).1) (FreeGroup.mk Z.2.1) (FreeGroup.mk Z.2.2)
        (FreeGroup.mk (occ i).2.1) (b ^ n) (bi ^ n) (roots i ^ n)
        hBobserver hBactive hInv hC hPword hQword hphase
      have hD' : D = rankCanonicalForm n (r - 1)
          (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
              Y.2.2) := by
        simpa only [(htTarget.after_context hji).1] using hD
      rw [(htObs.before_context hji).1, hc]
      exact hD'.trans hcomm
  refine ⟨hrecovery, (isRankTurn_iff n r C D).mpr ?_⟩
  obtain ⟨J, hperiod⟩ := htObs.fractional
  exact ⟨by rw [hC]; exact rankCanonicalForm_mem (hprev (r - 1) le_rfl) _,
    Z.1, Z.2.1, Z.2.2, c, J, htObs.maximal, htObs.relator, hperiod, hrecovery⟩

end BurnsideX.Proof
