/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions

/-! # Inversion of literal rank occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverting a fractional prefix first makes a suffix. Align its inverse
period again; no phase-independent measure or new-rank Core is needed. -/
theorem exists_inverse_rank_fractional_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hperiod : u <+: (List.replicate K a.toWord).flatten) :
    ∃ b : FreeGroup (Fin m), ∃ N : ℕ, b ^ n ∈ relators n r ∧
      b.toWord.length = a.toWord.length ∧
      FreeGroup.invRev u <+: (List.replicate N b.toWord).flatten := by
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
  have hup : FreeGroup.invRev u <:+: (List.replicate K (a⁻¹).toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv]
      using (invRev_isPrefix hperiod).isInfix
  obtain ⟨b, N, hb, hlen, hp⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a⁻¹ hainv (FreeGroup.invRev u) K hup
  refine ⟨b, N, hb, ?_, hp⟩
  simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlen

/-- Maximality is preserved by inversion, with the two outside contexts
exchanged. The aligned root may rotate when the occurrence is inverted. -/
theorem IsMaximalRankOccurrence.inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {L u R : List (Fin m × Bool)}
    (h : IsMaximalRankOccurrence n r A L u R) :
    IsMaximalRankOccurrence n r A⁻¹ (FreeGroup.invRev R)
      (FreeGroup.invRev u) (FreeGroup.invRev L) := by
  obtain ⟨hr, hword, ⟨a, K, ha, hp⟩, hmax⟩ :=
    (isMaximalRankOccurrence_iff n r A L u R).mp h
  obtain ⟨b, N, hb, _, hpinv⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev a ha u K hp
  apply (isMaximalRankOccurrence_iff n r A⁻¹ _ _ _).mpr
  refine ⟨hr, ?_, ⟨b, N, hb, hpinv⟩, ?_⟩
  · simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
  · intro L' u' R' hword' hperiod' hleft hright
    obtain ⟨c, J, hc, hp'⟩ := hperiod'
    obtain ⟨d, I, hd, _, hback⟩ := exists_inverse_rank_fractional_prefix
      m n hm hn hbound r hr hprev c hc u' J hp'
    have hwordback : A.toWord = FreeGroup.invRev R' ++
        FreeGroup.invRev u' ++ FreeGroup.invRev L' := by
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev,
        FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hword'
    have htotal := congrArg List.length (hword.symm.trans hwordback)
    simp only [List.length_append, FreeGroup.invRev_length] at htotal hleft hright
    have hsmall := hmax (FreeGroup.invRev R') (FreeGroup.invRev u')
      (FreeGroup.invRev L') hwordback ⟨d, I, hd, hback⟩ (by
        simp only [FreeGroup.invRev_length]
        omega) (by
        simp only [FreeGroup.invRev_length]
        omega)
    simpa only [FreeGroup.invRev_length] using hsmall

end BurnsideX.Proof
