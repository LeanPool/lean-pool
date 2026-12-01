/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeCapPeriodicOccurrence
public import LeanPool.BurnsideX.Proof.Turns.EqualPeriodPhase
public import LeanPool.BurnsideX.Proof.Turns.ShortTraceMiddleIntersection

/-! # The actual long label has the phase of the retained sixteen-period trace -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The unique long label contains the periodic middle. That middle is
longer than the fixed sixteen-period trace, so their actual overlap contains
a whole period. The conjugated relators consequently agree at their cuts. -/
theorem long_occurrence_phase_eq_of_sixteen_period_trace (m n : ℕ)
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
    (Y z T : List (Fin m × Bool)) (htrace : A.toWord = Y ++ z ++ T)
    (J : ℕ) (hz : z <+: (List.replicate J a.toWord).flatten)
    (hzlen : z.length = 16 * a.toWord.length)
    (L u R : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (B : ℕ)
    (hmax : IsMaximalRankOccurrence n s A L u R) (hb : b ^ n ∈ relators n s)
    (hu : u <+: (List.replicate B b.toWord).flatten)
    (hlong : 78 * b.toWord.length ≤ u.length) :
    FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹ =
      FreeGroup.mk Y * a ^ n * (FreeGroup.mk Y)⁻¹ := by
  obtain ⟨hlen, hmiddle⟩ := long_occurrence_in_free_caps_periodic_middle
    m n hm hn hbound s hs hprev A D P E a hword hD hE ha K hP
      L u R b B hmax hb hu hlong
  obtain ⟨M, v, S, _, hstart, hend, hunique⟩ :=
    exists_maximal_middle_containing_all_long_occurrences_with_interval
      m n hm hn hbound s hs hprev A D P E a hword hD hE ha K hP
  obtain ⟨hL, huEq, _⟩ := hunique L u R b B hmax hb hu hlong
  have hLbound : L.length ≤ D.toWord.length := by simpa only [hL] using hstart
  have hRbound : D.toWord.length + P.toWord.length ≤ L.length + u.length := by
    simpa only [hL, huEq] using hend
  have hPlong : 16 * a.toWord.length < P.toWord.length := by
    rw [hlen] at hmiddle
    omega
  have htraceMiddle := sixteen_period_trace_middle_intersection
    m n hm hn hbound s hs hprev A D P E a hword hD hE ha Y z T htrace J hz hzlen hPlong
  have hoverlap : a.toWord.length ≤
      min (L.length + u.length) (Y.length + z.length) - max L.length Y.length := by
    omega
  exact conjugated_relators_eq_of_equal_period_overlap m n hm hn hbound s hs hprev A
    L u R Y z T ((isMaximalRankOccurrence_iff n s A L u R).mp hmax).2.1
      htrace b a hb ha B J hu hz hlen hoverlap

end BurnsideX.Proof
