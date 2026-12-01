/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniformOverlap
public import LeanPool.BurnsideX.ART.Word.OccurrenceCrossing
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # At most one long maximal occurrence crosses a fixed cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the later-starting occurrence already has sixteen periods before a
cut crossed by the first, the maximal occurrences coincide. A strict crossing
would have an overlap longer than the uniform sixteen-period bound. -/
theorem IsMaximalRankOccurrence.eq_of_start_le_of_long_prefix_trace
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n r A L₁ u₁ R₁)
    (hmax₂ : IsMaximalRankOccurrence n r A L₂ u₂ R₂)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K M : ℕ) (hu₁ : u₁ <+: (List.replicate K a.toWord).flatten)
    (hu₂ : u₂ <+: (List.replicate M b.toWord).flatten) (cut : ℕ)
    (hstart : L₁.length ≤ L₂.length)
    (htrace : L₂.length + 16 * b.toWord.length ≤ cut)
    (hcross : cut ≤ L₁.length + u₁.length) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  by_cases hend : L₂.length + u₂.length ≤ L₁.length + u₁.length
  · exact hmax₁.eq_of_interval_containment A L₁ u₁ R₁ L₂ u₂ R₂ hmax₂ hstart hend
  · have hw₁ := ((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp hmax₁).2.1
    have hw₂ := ((isMaximalRankOccurrence_iff n r A L₂ u₂ R₂).mp hmax₂).2.1
    obtain ⟨s, c, t, hL₂, hu₁word, hu₂word, hR₁⟩ :=
      exists_pieces_of_crossing_literal_intervals A.toWord L₁ u₁ R₁ L₂ u₂ R₂
        hw₁ hw₂ hstart (by omega) (by omega)
    have ht : t ≠ [] := by
      intro hzero
      have hLlen := congrArg List.length hL₂
      have hu₁len := congrArg List.length hu₁word
      have hu₂len := congrArg List.length hu₂word
      simp only [hzero, List.length_append, List.length_nil, Nat.add_zero] at hLlen hu₁len hu₂len
      omega
    have hmax : IsMaximalRankOccurrence n r A L₁ (s ++ c) (t ++ R₂) := by
      simpa only [hu₁word, hR₁] using hmax₁
    have hsmall := (hmax.overlap_lt_sixteen_both m n hm hn hbound r hprev
      A L₁ s c t R₂ a b ha hb K M
        (by simpa only [hu₁word] using hu₁) (by simpa only [hu₂word] using hu₂) ht).2
    have hLlen := congrArg List.length hL₂
    have hulen := congrArg List.length hu₁word
    simp only [List.length_append] at hLlen hulen
    omega

/-- Two maximal occurrences crossing a cut and each having sixteen periods
before that cut coincide. No ordering of their starting positions is assumed. -/
theorem IsMaximalRankOccurrence.eq_of_long_prefixes_at_cut
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n r A L₁ u₁ R₁)
    (hmax₂ : IsMaximalRankOccurrence n r A L₂ u₂ R₂)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K M : ℕ) (hu₁ : u₁ <+: (List.replicate K a.toWord).flatten)
    (hu₂ : u₂ <+: (List.replicate M b.toWord).flatten) (cut : ℕ)
    (htrace₁ : L₁.length + 16 * a.toWord.length ≤ cut)
    (htrace₂ : L₂.length + 16 * b.toWord.length ≤ cut)
    (hcross₁ : cut ≤ L₁.length + u₁.length) (hcross₂ : cut ≤ L₂.length + u₂.length) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  by_cases hstart : L₁.length ≤ L₂.length
  · exact hmax₁.eq_of_start_le_of_long_prefix_trace m n hm hn hbound r hprev
      A L₁ u₁ R₁ L₂ u₂ R₂ hmax₂ a b ha hb K M hu₁ hu₂ cut hstart htrace₂ hcross₁
  · have h := hmax₂.eq_of_start_le_of_long_prefix_trace m n hm hn hbound r hprev
      A L₂ u₂ R₂ L₁ u₁ R₁ hmax₁ b a hb ha M K hu₂ hu₁ cut (by omega) htrace₁ hcross₂
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The corresponding uniqueness for sixteen-period traces after a cut.
Inverting the literal intervals moves the cut to the reversed position and
aligns the inverse roots without changing their lengths. -/
theorem IsMaximalRankOccurrence.eq_of_long_suffixes_at_cut
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L₁ u₁ R₁ L₂ u₂ R₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n r A L₁ u₁ R₁)
    (hmax₂ : IsMaximalRankOccurrence n r A L₂ u₂ R₂)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K M : ℕ) (hu₁ : u₁ <+: (List.replicate K a.toWord).flatten)
    (hu₂ : u₂ <+: (List.replicate M b.toWord).flatten) (cut : ℕ)
    (htrace₁ : cut + 16 * a.toWord.length ≤ L₁.length + u₁.length)
    (htrace₂ : cut + 16 * b.toWord.length ≤ L₂.length + u₂.length)
    (hcross₁ : L₁.length ≤ cut) (hcross₂ : L₂.length ≤ cut) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  have hr := ((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp hmax₁).1
  obtain ⟨c, J, hc, hclen, hcu⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev a ha u₁ K hu₁
  obtain ⟨d, I, hd, hdlen, hdu⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev b hb u₂ M hu₂
  have hlen₁ := congrArg List.length
    (((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp hmax₁).2.1)
  have hlen₂ := congrArg List.length
    (((isMaximalRankOccurrence_iff n r A L₂ u₂ R₂).mp hmax₂).2.1)
  simp only [List.length_append] at hlen₁ hlen₂
  have h := (hmax₁.inv m n hm hn hbound r hprev).eq_of_long_prefixes_at_cut
    m n hm hn hbound r hprev A⁻¹
      (FreeGroup.invRev R₁) (FreeGroup.invRev u₁) (FreeGroup.invRev L₁)
      (FreeGroup.invRev R₂) (FreeGroup.invRev u₂) (FreeGroup.invRev L₂)
      (hmax₂.inv m n hm hn hbound r hprev) c d hc hd J I hcu hdu (A.toWord.length - cut)
        (by simp only [FreeGroup.invRev_length, hclen]; omega)
        (by simp only [FreeGroup.invRev_length, hdlen]; omega)
        (by simp only [FreeGroup.invRev_length]; omega)
        (by simp only [FreeGroup.invRev_length]; omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev h.2.2
  · simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev h.2.1
  · simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev h.1

end BurnsideX.Proof
