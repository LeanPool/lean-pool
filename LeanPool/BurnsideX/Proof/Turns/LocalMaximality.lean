/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions
public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-!
# Maximality from immediate neighbours

Rank-r fractional words are closed under taking factors, after period alignment.
Consequently a strict interval enlargement gives a one-letter enlargement.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Excluding all one-letter extensions is sufficient for rank maximality.
This is proved from the interval definition and phase alignment, rather than
assumed as an additional Basic characterization. -/
theorem isMaximalRankOccurrence_of_no_one_letter_extension (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ R)
    (hperiod : ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n r ∧
      u <+: (List.replicate K a.toWord).flatten)
    (hleft : ∀ c L', L = L' ++ [c] → ∀ b : FreeGroup (Fin m), ∀ J : ℕ,
      b ^ n ∈ relators n r → ¬c :: u <+: (List.replicate J b.toWord).flatten)
    (hright : ∀ c R', R = c :: R' → ∀ b : FreeGroup (Fin m), ∀ J : ℕ,
      b ^ n ∈ relators n r → ¬u ++ [c] <+: (List.replicate J b.toWord).flatten) :
    IsMaximalRankOccurrence n r A L u R := by
  apply (isMaximalRankOccurrence_iff n r A L u R).mpr
  refine ⟨hr, hword, hperiod, ?_⟩
  intro L' v R' hword' hperiod' hstart hend
  by_contra hlong
  obtain ⟨s, t, hL, hR, hv⟩ := exists_pieces_of_literal_interval_containment
    A.toWord L u R L' v R' hword hword' hstart hend
  obtain ⟨a, K, ha, hvperiod⟩ := hperiod'
  by_cases hs : s = []
  · cases t with
    | nil =>
      simp only [hs, List.nil_append, List.append_nil] at hv
      subst v
      exact hlong le_rfl
    | cons c t =>
      have hsub : u ++ [c] <:+: v := ⟨[], t, by
        simp only [hv, hs, List.nil_append, List.append_assoc, List.singleton_append]⟩
      obtain ⟨b, J, hb, _, hprefix⟩ := exists_aligned_rank_period
        m n hm hn hbound r hr hprev a ha (u ++ [c]) K (hsub.trans hvperiod.isInfix)
      exact hright c (t ++ R') (by simpa only [List.cons_append] using hR) b J hb hprefix
  · obtain ⟨s₀, c, hsword⟩ : ∃ s₀ : List (Fin m × Bool), ∃ c, s = s₀ ++ [c] := by
      induction s using List.reverseRecOn with
      | nil => exact False.elim (hs rfl)
      | append_singleton s c _ => exact ⟨s, c, rfl⟩
    have hsub : c :: u <:+: v := ⟨s₀, t, by
      simp only [hv, hsword, List.append_assoc, List.singleton_append]⟩
    obtain ⟨b, J, hb, _, hprefix⟩ := exists_aligned_rank_period
      m n hm hn hbound r hr hprev a ha (c :: u) K (hsub.trans hvperiod.isInfix)
    exact hleft c (L' ++ s₀) (by simpa only [hsword, List.append_assoc] using hL) b J hb hprefix

/-- Moving an identical literal fractional word to identical immediate
neighbours preserves maximality. Only the two neighbouring letters and the
word itself matter; the rest of either ambient word may differ. -/
theorem IsMaximalRankOccurrence.of_same_neighbors (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R L' R' : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hwordB : B.toWord = L' ++ u ++ R')
    (hleft : L.getLast? = L'.getLast?) (hright : R.head? = R'.head?) :
    IsMaximalRankOccurrence n r B L' u R' := by
  obtain ⟨hr, _, hperiod, _⟩ := (isMaximalRankOccurrence_iff n r A L u R).mp hmax
  apply isMaximalRankOccurrence_of_no_one_letter_extension m n hm hn hbound r hr hprev
    B L' u R' hwordB hperiod
  · intro c L₀ hL b J hb hprefix
    have hlast : L.getLast? = some c := hleft.trans (by rw [hL, List.getLast?_concat])
    obtain ⟨S, hS⟩ := List.getLast?_eq_some_iff.mp hlast
    exact hmax.not_extend_left b J hb c hprefix S hS
  · intro c R₀ hR b J hb hprefix
    have hhead : R.head? = some c := hright.trans (by rw [hR, List.head?_cons])
    obtain ⟨T, hT⟩ := List.head?_eq_some_iff.mp hhead
    exact hmax.not_extend_right b J hb c hprefix T hT

end BurnsideX.Proof
