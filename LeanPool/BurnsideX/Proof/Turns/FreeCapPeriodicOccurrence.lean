/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection

/-! # Long occurrences in one periodic middle between two old free caps -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A seventy-eight-period occurrence has more than forty-eight periods
in the actual middle interval. Alignment there identifies the two period
lengths; the intersection endpoints are retained literally. -/
theorem long_occurrence_in_free_caps_periodic_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A D P E a : FreeGroup (Fin m))
    (hword : A.toWord = D.toWord ++ P.toWord ++ E.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hP : P.toWord <:+: (List.replicate K a.toWord).flatten)
    (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ)
    (hmax : IsMaximalRankOccurrence n s A L u R) (hb : b ^ n ∈ relators n s)
    (hu : u <+: (List.replicate J b.toWord).flatten)
    (hlong : 78 * b.toWord.length ≤ u.length) :
    b.toWord.length = a.toWord.length ∧
      48 * b.toWord.length <
        min (L.length + u.length) (D.toWord.length + P.toWord.length) -
          max L.length D.toWord.length := by
  have hocc := ((isMaximalRankOccurrence_iff n s A L u R).mp hmax).2.1
  have htotal := congrArg List.length hocc
  have htotal' := congrArg List.length hword
  simp only [List.length_append] at htotal htotal'
  have hleft : D.toWord.length ≤ L.length + u.length := by
    by_contra hbefore
    have huD : u <:+: D.toWord := isInfix_of_literal_interval_containment
      A.toWord L u R [] D.toWord (P.toWord ++ E.toWord) hocc
      (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound s hs hprev b D hb 15 J hD u huD hu.isInfix
    omega
  have hright : L.length ≤ D.toWord.length + P.toWord.length := by
    by_contra hafter
    have huE : u <:+: E.toWord := isInfix_of_literal_interval_containment
      A.toWord L u R (D.toWord ++ P.toWord) E.toWord [] hocc
      (by simpa only [List.append_nil] using hword)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound s hs hprev b E hb 15 J hE u huE hu.isInfix
    omega
  obtain ⟨x, y, z, hparts, hx, hy, hz, hxpos, hypos⟩ :=
    exists_positioned_three_intersection A.toWord L u R D.toWord P.toWord E.toWord
      hocc hword hleft hright
  have hxu : x <:+: u := by rw [hparts]; exact List.infix_append_left.trans List.infix_append_left
  have hyu : y <:+: u := by rw [hparts]; exact List.infix_append_right.trans List.infix_append_left
  have hzu : z <:+: u := by rw [hparts]; exact List.infix_append_right
  have hxshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s hs hprev b D hb 15 J hD x hx (hxu.trans hu.isInfix)
  have hzshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s hs hprev b E hb 15 J hE z hz (hzu.trans hu.isInfix)
  have hlen := congrArg List.length hparts
  simp only [List.length_append] at hlen
  have hylong : 48 * b.toWord.length < y.length := by omega
  obtain ⟨c, M, hc, hclen, hyc⟩ := exists_aligned_rank_period
    m n hm hn hbound s hs hprev b hb y J (hyu.trans hu.isInfix)
  have hsame := rank_period_length_eq_of_long_overlap m n hm hn hbound s hs hprev
    c a hc ha y M K hyc (hy.trans hP) (by rw [hclen]; omega)
  refine ⟨(hsame.trans hclen).symm, ?_⟩
  omega

/-- One maximal prolongation of the periodic middle is the ONLY possible
seventy-eight-period occurrence. This retains actual marked cuts, rather
than just asserting that two large bodies have equal period lengths. -/
theorem exists_maximal_middle_containing_all_long_occurrences_with_interval (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A D P E a : FreeGroup (Fin m))
    (hword : A.toWord = D.toWord ++ P.toWord ++ E.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hP : P.toWord <:+: (List.replicate K a.toWord).flatten) :
    ∃ M v S : List (Fin m × Bool), IsMaximalRankOccurrence n s A M v S ∧
      M.length ≤ D.toWord.length ∧
      D.toWord.length + P.toWord.length ≤ M.length + v.length ∧
      ∀ (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ),
        IsMaximalRankOccurrence n s A L u R → b ^ n ∈ relators n s →
        u <+: (List.replicate J b.toWord).flatten →
        78 * b.toWord.length ≤ u.length → L = M ∧ u = v ∧ R = S := by
  obtain ⟨c, J, hc, _, hPc⟩ :=
    exists_aligned_rank_period m n hm hn hbound s hs hprev a ha P.toWord K hP
  obtain ⟨M, v, S, hmaxP, hstart, hend⟩ := exists_maximalRankOccurrence_containing
    n s hs A D.toWord P.toWord E.toWord hword ⟨c, J, hc, hPc⟩
  obtain ⟨d, B, hd, hv⟩ :=
    ((isMaximalRankOccurrence_iff n s A M v S).mp hmaxP).2.2.1
  refine ⟨M, v, S, hmaxP, hstart, hend, ?_⟩
  intro L u R b N hmax hb hu hlong
  by_contra hne
  have hmiddle := (long_occurrence_in_free_caps_periodic_middle
    m n hm hn hbound s hs hprev A D P E a hword hD hE ha K hP
      L u R b N hmax hb hu hlong).2
  have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen
    m n hm hn hbound s hs hprev A L u R M v S hmax hmaxP hne
      b d hb hd N B hu hv).1
  omega

/-- Forget only the two enclosing interval bounds. -/
theorem exists_maximal_middle_containing_all_long_occurrences (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A D P E a : FreeGroup (Fin m))
    (hword : A.toWord = D.toWord ++ P.toWord ++ E.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hP : P.toWord <:+: (List.replicate K a.toWord).flatten) :
    ∃ M v S : List (Fin m × Bool), IsMaximalRankOccurrence n s A M v S ∧
      ∀ (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ),
        IsMaximalRankOccurrence n s A L u R → b ^ n ∈ relators n s →
        u <+: (List.replicate J b.toWord).flatten →
        78 * b.toWord.length ≤ u.length → L = M ∧ u = v ∧ R = S := by
  obtain ⟨M, v, S, hmax, _, _, hunique⟩ :=
    exists_maximal_middle_containing_all_long_occurrences_with_interval
      m n hm hn hbound s hs hprev A D P E a hword hD hE ha K hP
  exact ⟨M, v, S, hmax, hunique⟩

end BurnsideX.Proof
