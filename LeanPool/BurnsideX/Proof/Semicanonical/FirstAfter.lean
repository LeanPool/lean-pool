/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedPrefix
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions

/-! # Selecting the next large occurrence after the passed prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the whole word exceeds a passed-prefix bound, choose the first
θ-large maximal occurrence after the marked maximal occurrence. Its left
context still satisfies the passed-prefix bound, and its minimality is the
precise condition used by the barrier advancement proof. -/
theorem exists_first_large_occurrence_after_bounded_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ κ : ℚ) (hθ : 16 ≤ θ) (hθκ : θ ≤ κ) (A H : FreeGroup (Fin m))
    (O w U : List (Fin m × Bool)) (hbarrier : IsMaximalRankOccurrence n r A O w U)
    (hH : H.toWord = O ++ w) (hpassed : ¬HasLargeRankPower n r κ H)
    (hlarge : HasLargeRankPower n r κ A) :
    ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
      u <+: (List.replicate K a.toWord).flatten ∧ θ * a.toWord.length < (u.length : ℚ) ∧
      O.length < L.length ∧ ¬HasLargeRankPower n r κ (FreeGroup.mk L) ∧
      (∀ L' u' R' : List (Fin m × Bool), ∀ d : FreeGroup (Fin m), ∀ N : ℕ,
        IsMaximalRankOccurrence n r A L' u' R' → d ^ n ∈ relators n r →
        u' <+: (List.replicate N d.toWord).flatten → θ * d.toWord.length < (u'.length : ℚ) →
        O.length < L'.length → L.length ≤ L'.length) := by
  classical
  let P : ℕ → Prop := fun i => ∃ L u R : List (Fin m × Bool),
    ∃ a : FreeGroup (Fin m), ∃ K : ℕ, L.length = i ∧ IsMaximalRankOccurrence n r A L u R ∧
      a ^ n ∈ relators n r ∧ u <+: (List.replicate K a.toWord).flatten ∧
      θ * a.toWord.length < (u.length : ℚ) ∧ O.length < L.length
  have hex : ∃ i, P i := by
    obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ := hlarge.exists_maximal_occurrence
      m n hm hn hbound r hr hprev κ (hθ.trans hθκ) A
    have hafter : O.length < L.length := by
      by_contra hnot
      have hsmall := maximal_rank_occurrence_le_of_start_le_bounded_prefix n r (by omega) hr κ A H a
        O w U L u R hbarrier hmax (by omega) hH hpassed ha K hu
      exact hmeasure.not_ge hsmall
    exact ⟨L.length, L, u, R, a, K, rfl, hmax, ha, hu,
      (mul_le_mul_of_nonneg_right hθκ (Nat.cast_nonneg _)).trans_lt hmeasure, hafter⟩
  obtain ⟨L, u, R, a, K, hL, hmax, ha, hu, hmeasure, hafter⟩ := Nat.find_spec hex
  have hfirst : ∀ L' u' R' : List (Fin m × Bool), ∀ d : FreeGroup (Fin m), ∀ N : ℕ,
      IsMaximalRankOccurrence n r A L' u' R' → d ^ n ∈ relators n r →
      u' <+: (List.replicate N d.toWord).flatten → θ * d.toWord.length < (u'.length : ℚ) →
      O.length < L'.length → L.length ≤ L'.length := by
    intro L' u' R' d N hmax' hd hu' hmeasure' hafter'
    rw [hL]
    exact Nat.find_min' hex ⟨L', u', R', d, N, rfl, hmax', hd, hu', hmeasure', hafter'⟩
  refine ⟨L, u, R, a, K, hmax, ha, hu, hmeasure, hafter, ?_, hfirst⟩
  intro hbad
  obtain ⟨N, x, V, c, J, hxMax, hc, hx, hlargeX⟩ := hbad.exists_maximal_occurrence
    m n hm hn hbound r hr hprev κ (hθ.trans hθκ) (FreeGroup.mk L)
  have hLword : (FreeGroup.mk L).toWord = L := by rw [FreeGroup.toWord_mk,
      hmax.reduced_parts.1.reduce_eq]
  have hxword : L = N ++ x ++ V := by
    simpa only [hLword] using ((isMaximalRankOccurrence_iff n r (FreeGroup.mk L) N x V).mp
        hxMax).2.1
  have htrace : A.toWord = N ++ x ++ (V ++ u ++ R) := by
    simpa only [hxword, List.append_assoc] using ((isMaximalRankOccurrence_iff n r A L u R).mp
        hmax).2.1
  have hxlong : 16 * c.toWord.length ≤ x.length := by
    have hq := (mul_le_mul_of_nonneg_right (hθ.trans hθκ) (Nat.cast_nonneg c.toWord.length)).trans
        hlargeX.le
    exact_mod_cast hq
  obtain ⟨M, v, T, d, I, hnewMax, hd, hv, hdlen, hstart, _, hxv⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      A N x (V ++ u ++ R) htrace c hc J hx hxlong
  have hnewLarge : κ * d.toWord.length < (v.length : ℚ) := by
    rw [hdlen]
    exact hlargeX.trans_le (Nat.cast_le.mpr hxv.length_le)
  have hbefore : M.length < L.length := by
    have hcpos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h))
    have hlen := congrArg List.length hxword
    simp only [List.length_append] at hlen
    omega
  by_cases hafterM : O.length < M.length
  · have hmin := hfirst M v T d I hnewMax hd hv
      ((mul_le_mul_of_nonneg_right hθκ (Nat.cast_nonneg _)).trans_lt hnewLarge) hafterM
    omega
  · have hsmall := maximal_rank_occurrence_le_of_start_le_bounded_prefix n r (by omega) hr κ A H d
      O w U M v T hbarrier hnewMax (by omega) hH hpassed hd I hv
    exact hnewLarge.not_ge hsmall

end BurnsideX.Proof
