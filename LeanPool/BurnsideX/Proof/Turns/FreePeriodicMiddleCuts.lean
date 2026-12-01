/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.Proof.Turns.OutsideTraces
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle
public import LeanPool.BurnsideX.Proof.Turns.CutFamilies

/-! # The actual boundary families of a separately free periodic middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long mark meeting the displayed middle has a sixteen-period outside
trace, except possibly for the actual maximal prolongation of its periodic
piece.  All cuts refer to the same source word. -/
theorem rank_free_periodic_middle_boundary_alternative (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P D z E S : List (Fin m × Bool))
    (hword : A.toWord = P ++ D ++ z ++ E ++ S)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      a ^ n ∈ relators n s ∧ z <+: (List.replicate K a.toWord).flatten) :
    (∀ (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ),
      IsMaximalRankOccurrence n s A L u R → b ^ n ∈ relators n s →
      u <+: (List.replicate J b.toWord).flatten →
      78 * b.toWord.length ≤ u.length →
      P.length ≤ L.length + u.length → L.length ≤ P.length + (D ++ z ++ E).length →
      L.length + 16 * b.toWord.length ≤ P.length ∨
        P.length + (D ++ z ++ E).length + 16 * b.toWord.length ≤ L.length + u.length) ∨
    (∃ M v T : List (Fin m × Bool), IsMaximalRankOccurrence n s A M v T ∧
      M.length ≤ P.length + D.length ∧
      P.length + D.length + z.length ≤ M.length + v.length ∧
      ∀ (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ),
        IsMaximalRankOccurrence n s A L u R → b ^ n ∈ relators n s →
        u <+: (List.replicate J b.toWord).flatten →
        78 * b.toWord.length ≤ u.length →
        P.length ≤ L.length + u.length → L.length ≤ P.length + (D ++ z ++ E).length →
        (L.length + 16 * b.toWord.length ≤ P.length ∨
          P.length + (D ++ z ++ E).length + 16 * b.toWord.length ≤ L.length + u.length) ∨
        (L = M ∧ u = v ∧ R = T)) := by
  have hwhole : A.toWord = P ++ (D ++ z ++ E) ++ S := by
    simpa only [List.append_assoc] using hword
  have hfreeCase
      (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 46 b.toWord).flatten <:+: D ++ z ++ E) :
      ∀ (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ),
        IsMaximalRankOccurrence n s A L u R → b ^ n ∈ relators n s →
        u <+: (List.replicate J b.toWord).flatten →
        78 * b.toWord.length ≤ u.length →
        P.length ≤ L.length + u.length → L.length ≤ P.length + (D ++ z ++ E).length →
        L.length + 16 * b.toWord.length ≤ P.length ∨
          P.length + (D ++ z ++ E).length + 16 * b.toWord.length ≤ L.length + u.length := by
    intro L u R b J hmax hb hu hlong hleft hright
    exact free_middle_occurrence_has_boundary_trace m n hm hn hbound s hs hprev b hb J
      A.toWord L u R P (D ++ z ++ E) S hu
      ((isMaximalRankOccurrence_iff n s A L u R).mp hmax).2.1 hwhole
      hlong hleft hright hfree
  rcases hz with rfl | ⟨a, K, ha, hz⟩
  · apply Or.inl
    apply hfreeCase
    intro b hb hsub
    have hfree : ¬(List.replicate 30 b.toWord).flatten <:+: D ++ E :=
      not_replicate_infix_append b.toWord D E 15 15 (hD b hb) (hE b hb)
    apply hfree
    exact (flatten_replicate_prefix b.toWord (show 30 ≤ 46 by omega)).isInfix.trans
      (by simpa only [List.append_nil] using hsub)
  by_cases hshort : z.length < 16 * a.toWord.length
  · apply Or.inl
    apply hfreeCase
    intro b hb
    exact not_replicate_infix_append b.toWord (D ++ z) E (15 + 16) 15
      (not_replicate_infix_append b.toWord D z 15 16 (hD b hb)
        (not_rank_power_sixteen_in_short_fractional m n hm hn hbound s hs hprev
          a ha z K hz.isInfix hshort b hb)) (hE b hb)
  obtain ⟨M, v, T, hmaxV, hstart, hend⟩ := exists_maximalRankOccurrence_containing n s hs A
    (P ++ D) z (E ++ S) (by simpa only [List.append_assoc] using hword) ⟨a, K, ha, hz⟩
  apply Or.inr
  refine ⟨M, v, T, hmaxV, ?_, ?_, ?_⟩
  · simpa only [List.length_append] using hstart
  · simpa only [List.length_append] using hend
  intro L u R b J hmax hb hu hlong hleft hright
  by_cases hsame : L = M ∧ u = v ∧ R = T
  · exact Or.inr hsame
  have hmiddle := (noncentral_complement_intersection_lt_thirtyone m n hm hn hbound s hs hprev
    A P D z E S L u R M v T hword hmax hmaxV hsame a b ha hb K J hz hu
    (by omega) (by simpa only [List.length_append] using hstart)
    (by simpa only [List.length_append] using hend) hD hE).1
  obtain ⟨x, y, t, hparts, _, hxpos, hypos⟩ := exists_positioned_middle_intersection
    A.toWord L u R P (D ++ z ++ E) S
      ((isMaximalRankOccurrence_iff n s A L u R).mp hmax).2.1 hwhole hleft hright
  have hlen := congrArg List.length hparts
  simp only [List.length_append] at hlen hmiddle
  have hapos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n s (by omega) hs b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  apply Or.inl
  simp only [List.length_append] at hright ⊢
  omega

/-- At most three actual rooted long marks meet the closed middle interval:
one at each outside cut and the single central prolongation. -/
theorem rank_free_periodic_middle_crossing_card_le_three (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P D z E S : List (Fin m × Bool))
    (hword : A.toWord = P ++ D ++ z ++ E ++ S)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      a ^ n ∈ relators n s ∧ z <+: (List.replicate K a.toWord).flatten)
    (marks : Finset ((List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)) × FreeGroup (Fin m)))
    (hmarks : ∀ p ∈ marks,
      IsMaximalRankOccurrence n s A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n s ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        78 * p.2.toWord.length ≤ p.1.2.1.length)
    (hpos : ∀ p ∈ marks,
      P.length ≤ p.1.1.length + p.1.2.1.length ∧
      p.1.1.length ≤ P.length + (D ++ z ++ E).length) : marks.card ≤ 3 := by
  classical
  have hdata : ∀ p ∈ marks,
      IsMaximalRankOccurrence n s A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n s ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten := by
    intro p hp
    obtain ⟨hmax, hb, K, hu, _⟩ := hmarks p hp
    exact ⟨hmax, hb, K, hu⟩
  obtain hboundary | ⟨M, v, T, _, _, _, hboundary⟩ :=
    rank_free_periodic_middle_boundary_alternative m n hm hn hbound s hs hprev
      A P D z E S hword hD hE hz
  · apply (long_cut_families_card_le_two m n hm hn hbound s hprev A P.length
      (P.length + (D ++ z ++ E).length) marks hdata hpos ?_).trans (by omega)
    intro p hp
    obtain ⟨hmax, hb, K, hu, hlong⟩ := hmarks p hp
    exact hboundary _ _ _ _ K hmax hb hu hlong (hpos p hp).1 (hpos p hp).2
  let central := marks.filter (fun p => p.1.1 = M ∧ p.1.2.1 = v ∧ p.1.2.2 = T)
  let boundary := marks.filter (fun p => ¬(p.1.1 = M ∧ p.1.2.1 = v ∧ p.1.2.2 = T))
  have hcentral : central.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hpL, hpu, hpR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqL, hqu, hqR⟩ := Finset.mem_filter.mp hq
    obtain ⟨hmaxp, hap, K, hup, hlong⟩ := hmarks p hp
    obtain ⟨_, haq, J, huq, _⟩ := hmarks q hq
    have hbody : q.1.2.1 = p.1.2.1 := hqu.trans hpu.symm
    have hroot : p.2 = q.2 := eq_of_aligned_rank_periods_long n s (by omega) hs
      p.2 q.2 hap haq p.1.2.1 K J hup (by simpa only [hbody] using huq) (by omega)
    apply Prod.ext
    · apply Prod.ext (hpL.trans hqL.symm)
      exact Prod.ext (hpu.trans hqu.symm) (hpR.trans hqR.symm)
    · exact hroot
  have hboundaryCard : boundary.card ≤ 2 := by
    apply long_cut_families_card_le_two m n hm hn hbound s hprev A P.length
      (P.length + (D ++ z ++ E).length) boundary
      (fun p hp => hdata p (Finset.mem_filter.mp hp).1)
      (fun p hp => hpos p (Finset.mem_filter.mp hp).1)
    intro p hp
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmax, hb, K, hu, hlong⟩ := hmarks p hp
    exact (hboundary _ _ _ _ K hmax hb hu hlong (hpos p hp).1 (hpos p hp).2).resolve_right hne
  have hcover : marks ⊆ boundary ∪ central := by
    intro p hp
    by_cases hc : p.1.1 = M ∧ p.1.2.1 = v ∧ p.1.2.2 = T
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, hc⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, hc⟩))
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le boundary central).trans (by omega))

end BurnsideX.Proof
