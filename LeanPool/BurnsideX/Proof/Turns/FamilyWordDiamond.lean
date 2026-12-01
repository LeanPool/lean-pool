/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyTransportUniqueness
public import LeanPool.BurnsideX.Proof.Turns.OverlapCommutation

/-! # The word component of the marked-family two-step diamond -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two active family turns normalize to the same final word in either
order. Their actual transport contracts fix the left action and the right
endpoint relator; no unproved commutation or global rank realization is used. -/
theorem family_two_turn_words_commute {ι : Type*} [LinearOrder ι]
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
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (B₁ B₂ C₁ C₂ : FreeGroup (Fin m))
    (y z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (b c : FreeGroup (Fin m)) (P Q U V : List (Fin m × Bool))
    (hy : RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) B₁
      (occ j) (roots j) (cores j) (leftCaps j) (rightCaps j) y b P Q)
    (hz : RankTurnOccurrenceTransportHypotheses m n r E j i (lengths i) B₂
      (occ i) (roots i) (cores i) (leftCaps i) (rightCaps i) z c U V)
    (hB₁ : B₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (hB₂ : B₂ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ j).1 * (roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1 * FreeGroup.mk
          (occ j).2.2))
    (hC₁ : C₁ = rankCanonicalForm n (r - 1) (FreeGroup.mk y.1 * (b ^ n)⁻¹ * FreeGroup.mk y.2.1 *
        FreeGroup.mk y.2.2))
    (hC₂ : C₂ = rankCanonicalForm n (r - 1) (FreeGroup.mk z.1 * (c ^ n)⁻¹ * FreeGroup.mk z.2.1 *
        FreeGroup.mk z.2.2)) :
    C₁ = C₂ := by
  have hc : c = roots i := hz.root_eq_of_before (by omega) hr hij (h.relator i hi)
    (h.fractional i hi) (h.core_decomposition i hi) (h.period_length i hi) (h.core_long i hi)
  obtain ⟨K, hpOld⟩ := h.fractional j hj
  obtain ⟨J, hpNew⟩ := hy.fractional
  have hOldBound := h.upper_le_n_sub_fortysix hj
  have hOldN : (occ j).2.1 <+: (List.replicate n (roots j).toWord).flatten :=
    prefix_replicate_of_prefix_length_le (roots j).toWord (occ j).2.1 K n hpOld
      (hOldBound.trans (Nat.mul_le_mul_right (roots j).toWord.length (Nat.sub_le n 46)))
  have hn46 : n * lengths j = (n - 46) * lengths j + 46 * lengths j := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  rw [h.period_length j hj] at hOldBound
  have hNewN : y.2.1 <+: (List.replicate n b.toWord).flatten :=
    prefix_replicate_of_prefix_length_le b.toWord y.2.1 J n hpNew (by
      rw [hy.period_length]
      have hchange := hy.length_upper_change
      omega)
  have hxOld : cores j ++ rightCaps j <:+ (occ j).2.1 :=
    ⟨leftCaps j, by simpa only [List.append_assoc] using (h.core_decomposition j hj).symm⟩
  have hxNew : cores j ++ rightCaps j <:+ y.2.1 :=
    ⟨P, by simpa only [(hy.after_context hij).2, List.append_assoc] using
        hy.core_decomposition.symm⟩
  have hphase := conjugated_relator_eq_of_common_long_suffix m n hm hn hbound r hr hprev
    (roots j) b (h.relator j hj) hy.relator (occ j).2.1 y.2.1 (cores j ++ rightCaps j)
      hOldN hNewN hxOld hxNew (by
        rw [h.period_length j hj, List.length_append]
        have hlong := h.core_long j hj
        omega)
  have hA₁ : A = FreeGroup.mk (occ i).1 * FreeGroup.mk (occ i).2.1 * FreeGroup.mk (occ i).2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      (((isMaximalRankOccurrence_iff n r A (occ i).1 (occ i).2.1 (occ i).2.2).mp (h.maximal i
          hi)).2.1)
  have hA₂ : A = FreeGroup.mk (occ j).1 * FreeGroup.mk (occ j).2.1 * FreeGroup.mk (occ j).2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      (((isMaximalRankOccurrence_iff n r A (occ j).1 (occ j).2.1 (occ j).2.2).mp (h.maximal j
          hj)).2.1)
  have hPword : B₁ = FreeGroup.mk y.1 * FreeGroup.mk y.2.1 * FreeGroup.mk (occ j).2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, (hy.after_context hij).1] using congrArg
        FreeGroup.mk
      (((isMaximalRankOccurrence_iff n r B₁ y.1 y.2.1 y.2.2).mp hy.maximal).2.1)
  have hQword : B₂ = FreeGroup.mk (occ i).1 * FreeGroup.mk z.2.1 * FreeGroup.mk z.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, (hz.before_context hij).1] using congrArg
        FreeGroup.mk
      (((isMaximalRankOccurrence_iff n r B₂ z.1 z.2.1 z.2.2).mp hz.maximal).2.1)
  rw [(hy.after_context hij).1] at hC₁
  rw [(hz.before_context hij).1, hc] at hC₂
  apply hC₁.trans
  apply Eq.trans _ hC₂.symm
  exact canonicalForm_commutes_of_endpoint_correspondence (hprev (r - 1) le_rfl)
    A (FreeGroup.mk (occ i).1) (FreeGroup.mk (occ i).2.1) (FreeGroup.mk (occ i).2.2)
    (FreeGroup.mk (occ j).1) (FreeGroup.mk (occ j).2.1) (FreeGroup.mk (occ j).2.2) B₁ B₂
    (FreeGroup.mk y.1) (FreeGroup.mk z.2.1) (FreeGroup.mk z.2.2) (FreeGroup.mk y.2.1)
    (roots i ^ n) (roots j ^ n) (b ^ n) hA₁ hA₂ hB₁ hB₂ hPword hQword hphase.symm

end BurnsideX.Proof
