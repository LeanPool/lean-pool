/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.BoundaryCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport

/-! The old eligible mark loses fewer than31 periods AFTER the supplied
preparation prefix, by the existing free-cap intersection bound. Its common
trace before that SAME prefix therefore has more than47 periods. -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem prepared_input_long_mark_has_trace_at_actual_prefix
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (A C a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s)
    (P D u R M z T tailC : List (Fin m × Bool)) (K J : ℕ)
    (hA : A.toWord = P ++ D ++ u ++ R) (hC : C.toWord = P ++ tailC)
    (hFree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
      ¬(List.replicate 15 c.toWord).flatten <:+: D)
    (hU : IsMaximalRankOccurrence n s A (P ++ D) u R)
    (hZ : IsMaximalRankOccurrence n s A M z T)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten)
    (huLong : 16 * a.toWord.length ≤ u.length)
    (hzLong : 78 * b.toWord.length ≤ z.length)
    (hBefore : M.length < (P ++ D).length) :
    (∃ S : List (Fin m × Bool), IsMaximalRankOccurrence n s C M z S ∧
      M.length + z.length < P.length) ∨
    (∃ v S : List (Fin m × Bool), ∃ I : ℕ, ∃ trace : List (Fin m × Bool),
      IsMaximalRankOccurrence n s C M v S ∧
      v <+: (List.replicate I b.toWord).flatten ∧
      trace <+: z ∧ trace <+: v ∧
      47 * b.toWord.length < trace.length ∧ M.length + trace.length = P.length) := by
  have hA' : A.toWord = P ++ (D ++ u ++ R) := by
    simpa only [List.append_assoc] using hA
  by_cases hInterior : M.length + z.length < P.length
  · obtain ⟨rest, _hne, _hCut, _hTail, hMax⟩ :=
      exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound s hprev
        A C P (D ++ u ++ R) tailC M z T hA' hC hZ hInterior
    exact Or.inl ⟨rest ++ tailC, hMax, hInterior⟩
  · have hEnd := hZ.end_lt_of_start_lt A M z T (P ++ D) u R hU hBefore
    have hDifferent : ¬(M = P ++ D ∧ z = u ∧ T = R) := by
      intro h
      have hLength := congrArg List.length h.1
      omega
    have hIntersection := (noncentral_complement_intersection_lt_thirtyone m n hm hn hbound
      s hs hprev A P D u [] R M z T (P ++ D) u R
      (by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hA)
      hZ hU hDifferent a b ha hb K J hu hz huLong
      (by simp only [List.length_append]; exact le_rfl)
      (by simp only [List.length_append]; exact le_rfl) hFree
      (fun c hc hSub => hFree c hc (hSub.trans List.nil_infix))).1
    have hStart : M.length < P.length := by
      simp only [List.length_append, List.length_nil, Nat.add_zero] at hIntersection hEnd
      omega
    have hWord := ((isMaximalRankOccurrence_iff n s A M z T).mp hZ).2.1
    have hTotal := congrArg List.length (hWord.symm.trans hA')
    simp only [List.length_append] at hTotal
    obtain ⟨x, y, t, hP, hBody, _hRight, _hSuffix⟩ :=
      exists_pieces_of_crossing_literal_intervals A.toWord M z T P (D ++ u ++ R) []
        hWord (by simpa only [List.append_nil] using hA')
        hStart.le (by simp only [List.length_append]; omega) (by omega)
    have hPLength := congrArg List.length hP
    have hBodyLength := congrArg List.length hBody
    simp only [List.length_append] at hPLength hBodyLength
    have hxLong : 47 * b.toWord.length < x.length := by
      simp only [List.length_append, List.length_nil, Nat.add_zero] at hIntersection hEnd
      omega
    have hxPeriod : x <+: (List.replicate J b.toWord).flatten :=
      (show x <+: z from ⟨y, hBody.symm⟩).trans hz
    have hTraceC : C.toWord = M ++ x ++ tailC := by
      rw [hC, hP]
    obtain ⟨M', v, S, c, I, hMax, hc, hPeriod, _hLength, hStart', hEnd', _hCount⟩ :=
      exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound s hs hprev
        C M x tailC hTraceC b hb J hxPeriod (by omega)
    have hM : M' = M := IsMaximalRankOccurrence.left_eq_of_shared_long_prefix
      m n hm hn hbound s hs hprev A C M x y T tailC M' v S
        (by simpa only [hBody] using hZ) hTraceC hMax b hb J
        (by simpa only [hBody] using hz) (by omega) hStart' hEnd'
    rw [hM] at hMax hEnd'
    have hNewWord := ((isMaximalRankOccurrence_iff n s C M v S).mp hMax).2.1
    have hTails : x ++ tailC = v ++ S := by
      apply List.append_cancel_left (as := M)
      simpa only [List.append_assoc] using hTraceC.symm.trans hNewWord
    have hxV : x <+: v := List.prefix_of_prefix_length_le
      (show x <+: v ++ S from ⟨tailC, hTails⟩) (List.prefix_append _ _) (by omega)
    have hRoot := eq_of_aligned_rank_periods_long n s (by omega) hs b c hb hc x J I
      hxPeriod (hxV.trans hPeriod) (by omega)
    rw [← hRoot] at hPeriod
    exact Or.inr ⟨v, S, I, x, hMax, hPeriod, ⟨y, hBody.symm⟩, hxV, hxLong, by omega⟩

end BurnsideX.Proof
