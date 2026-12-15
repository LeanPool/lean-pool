/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedActualPrefixTrace
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerSpan

/-! # The actual input trace exposed in the retained left corridor

The same source suffix chosen by the correction packet contains both later
periodic markers. An input mark reaching the preparation cut cannot start
before the first of those markers. Its whole prefix trace therefore lies in
that retained suffix, and yields31 copies without a second correction loss.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem prepared_input_mark_exposes_thirtyone_in_retained_left_tail
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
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
    (hBefore : M.length < (P ++ D).length)
    (foreign c : FreeGroup (Fin m)) (hPrimitive : IsPrimitive foreign)
    (hCanonical : IsCyclicallyCanonical n (s - 1) foreign)
    (hAbsent : foreign ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s)
    (block H leftHead leftTail cap before after : List (Fin m × Bool))
    (hRotated : List.IsRotated block foreign.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hPrefixCut : P = leftHead ++ leftTail)
    (hTailCut : leftTail = before ++ block ++ (List.replicate 15 c.toWord).flatten ++ after) :
    (∃ S : List (Fin m × Bool), IsMaximalRankOccurrence n s C M z S ∧
      M.length + z.length < P.length) ∨
    (∃ v S : List (Fin m × Bool), ∃ I : ℕ, ∃ trace : List (Fin m × Bool),
      IsMaximalRankOccurrence n s C M v S ∧
      v <+: (List.replicate I b.toWord).flatten ∧
      trace <+: z ∧ trace <+: v ∧
      47 * b.toWord.length < trace.length ∧ M.length + trace.length = P.length ∧
      trace <:+: leftTail ∧ (List.replicate 31 b.toWord).flatten <:+: cap ++ leftTail) := by
  rcases prepared_input_long_mark_has_trace_at_actual_prefix hm hn hbound (by omega) hprev
      A C a b ha hb P D u R M z T tailC K J hA hC hFree hU hZ hu hz huLong hzLong hBefore
      with hWhole | ⟨v, S, I, trace, hMax, hPeriod, hTraceOld, hTraceNew, hLong, hEnd⟩
  · exact Or.inl hWhole
  · have hMarkWord := ((isMaximalRankOccurrence_iff n s C M v S).mp hMax).2.1
    have hSpanWord : C.toWord = (leftHead ++ before) ++
        (block ++ (List.replicate 15 c.toWord).flatten) ++ (after ++ tailC) := by
      simpa only [hPrefixCut, hTailCut, List.append_assoc] using hC
    have hPosition : (leftHead ++ before).length < M.length := by
      by_contra hNot
      have hSpan : block ++ (List.replicate 15 c.toWord).flatten <:+: v := by
        apply isInfix_of_literal_interval_containment C.toWord (leftHead ++ before)
          (block ++ (List.replicate 15 c.toWord).flatten) (after ++ tailC) M v S
          hSpanWord hMarkWord (by omega)
        have hFits := hTraceNew.length_le
        have hPrefixLength := congrArg List.length hPrefixCut
        have hTailLength := congrArg List.length hTailCut
        simp only [List.length_append] at hPrefixLength hTailLength ⊢
        omega
      exact not_periodic_marker_span_in_relator_fraction m n hm hn hbound s hs hprev
        foreign b c hPrimitive hCanonical hAbsent hb hc block H hRotated hBlock I
          (hSpan.trans hPeriod.isInfix)
    obtain ⟨rest, hRest⟩ := hTraceNew
    have hTraceWord : C.toWord = M ++ trace ++ (rest ++ S) := by
      simpa only [← hRest, List.append_assoc] using hMarkWord
    have hTailWord : C.toWord = leftHead ++ leftTail ++ tailC := by
      simpa only [hPrefixCut, List.append_assoc] using hC
    have hTraceIn : trace <:+: leftTail := by
      apply isInfix_of_literal_interval_containment C.toWord M trace (rest ++ S)
        leftHead leftTail tailC hTraceWord hTailWord
      · simp only [List.length_append] at hPosition
        omega
      · have hPrefixLength := congrArg List.length hPrefixCut
        simp only [List.length_append] at hPrefixLength ⊢
        omega
    have hTracePeriod : trace <+: (List.replicate I b.toWord).flatten :=
      (show trace <+: v from ⟨rest, hRest⟩).trans hPeriod
    have hCopies : (List.replicate 31 b.toWord).flatten <+: trace :=
      List.prefix_of_prefix_length_le
        (flatten_replicate_prefix b.toWord (Nat.le_max_left 31 I))
        (hTracePeriod.trans (flatten_replicate_prefix b.toWord (Nat.le_max_right 31 I)))
        (by simp only [PowerRemainder.length_flatten_replicate]; omega)
    apply Or.inr
    refine ⟨v, S, I, trace, hMax, hPeriod, hTraceOld, ⟨rest, hRest⟩, hLong, hEnd,
      hTraceIn, hCopies.isInfix.trans (hTraceIn.trans ?_)⟩
    exact ⟨cap, [], by simp only [List.append_nil]⟩

end BurnsideX.Proof
