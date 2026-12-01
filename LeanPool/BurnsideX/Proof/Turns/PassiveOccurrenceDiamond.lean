/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PassiveCutDiamond
public import LeanPool.BurnsideX.Proof.Turns.MarkedData

/-! # Full passive occurrence-data coherence in a two-step diamond -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A passive observer has identical occurrence, root and core contexts
after two active turn orders reach their common final word. It need not be
an active family member and needs no upper bound. Its actual marked cut,
not merely the core word, is identified before applying maximal uniqueness. -/
theorem passive_two_turn_occurrence_data_eq {ι : Type*} [LinearOrder ι]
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
    (i j k : ι) (hi : i ∈ S) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoot coreRoot : FreeGroup (Fin m)) (core oldLeft oldRight : List (Fin m × Bool))
        (d : ℕ)
    (hmaxObserver : IsMaximalRankOccurrence n r A observer.1 observer.2.1 observer.2.2)
    (hobserverCore : observer.2.1 = oldLeft ++ core ++ oldRight)
    (hcoreRelator : coreRoot ^ n ∈ relators n r)
    (hcoreLength : coreRoot.toWord.length = d)
    (hcoreFractional : ∃ K : ℕ, core <+: (List.replicate K coreRoot.toWord).flatten)
    (hcoreLong : 16 * d ≤ core.length)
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
    z₁ = z₂ ∧ c₁ = c₂ ∧ U₁ = U₂ ∧ V₁ = V₂ := by
  have hmark : z₁.1 ++ U₁ = z₂.1 ++ U₂ := by
    rcases lt_trichotomy k i with hkiOrder | hkiOrder | hik
    · have hkjOrder := lt_trans hkiOrder hij
      rw [(hz₁.before_context hkjOrder).1, (hz₁.before_context hkjOrder).2,
        (hy₁.before_context hkiOrder).1, (hy₁.before_context hkiOrder).2,
        (hz₂.before_context hkiOrder).1, (hz₂.before_context hkiOrder).2,
        (hy₂.before_context hkjOrder).1, (hy₂.before_context hkjOrder).2]
    · exact False.elim (hki hkiOrder)
    · rcases lt_trichotomy k j with hkjOrder | hkjOrder | hjk
      · exact passive_marked_cut_eq_of_straddling_turns m n hbound r hr hprev h i j k hi hik
          hkjOrder
          observer observerRoot core oldLeft oldRight d hmaxObserver hobserverCore
          B₁ B₂ C y₁ y₂ yi z₁ z₂ b₁ b₂ bi c₁ c₂ P₁ Q₁ P₂ Q₂ Pi Qi U₁ V₁ U₂ V₂
          hy₁ hy₂ hyi hz₁ hz₂ hB₁ hC
      · exact False.elim (hkj hkjOrder)
      · have hword₁ := ((isMaximalRankOccurrence_iff n r C z₁.1 z₁.2.1 z₁.2.2).mp hz₁.maximal).2.1
        have hword₂ := ((isMaximalRankOccurrence_iff n r C z₂.1 z₂.2.1 z₂.2.2).mp hz₂.maximal).2.1
        apply List.append_cancel_right (bs := core ++ oldRight ++ observer.2.2)
        simpa only [hz₁.core_decomposition, hz₂.core_decomposition,
          (hz₁.after_context hjk).1, (hz₁.after_context hjk).2,
          (hy₁.after_context hik).1, (hy₁.after_context hik).2,
          (hz₂.after_context hik).1, (hz₂.after_context hik).2,
          (hy₂.after_context hjk).1, (hy₂.after_context hjk).2, List.append_assoc]
          using hword₁.symm.trans hword₂
  obtain ⟨K, hperiod⟩ := hcoreFractional
  exact marked_rank_occurrence_data_eq m n hm hn hbound r hr hprev C coreRoot c₁ c₂
    hcoreRelator hz₁.relator hz₂.relator core K hperiod
      (by simpa only [hcoreLength] using hcoreLong)
      (hz₁.period_length.trans (hcoreLength).symm)
      z₁ z₂ U₁ V₁ U₂ V₂ hz₁.maximal hz₂.maximal hz₁.fractional hz₂.fractional
      hz₁.core_decomposition hz₂.core_decomposition hmark

end BurnsideX.Proof
