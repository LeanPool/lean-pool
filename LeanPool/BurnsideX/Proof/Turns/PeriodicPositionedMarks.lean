/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicOccurrenceTranslation
public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality

/-! # Positioned maximal marks translated within the actual periodic middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Translate a maximal mark inside a displayed periodic middle to any strict
interior cut of the same phase. The ambient word is unchanged; the two literal
neighbours and the exact new prefix length are retained. -/
theorem IsMaximalRankOccurrence.at_periodic_position (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (w left right P u Q : List (Fin m × Bool))
    (p t : ℕ) (hperiod : List.HasPeriod w p) (hword : w = P ++ u ++ Q)
    (hP : P ≠ []) (hQ : Q ≠ [])
    (hmax : IsMaximalRankOccurrence n s A (left ++ P) u (Q ++ right))
    (hphase : P.length % p = t % p) (ht : 0 < t) (hfit : t + u.length < w.length) :
    ∃ P' Q' : List (Fin m × Bool),
      w = P' ++ u ++ Q' ∧ P'.length = t ∧ P' ≠ [] ∧ Q' ≠ [] ∧
      P.getLast? = P'.getLast? ∧ Q.head? = Q'.head? ∧
      IsMaximalRankOccurrence n s A (left ++ P') u (Q' ++ right) ∧
      (left ++ P').length = left.length + t := by
  obtain ⟨P', Q', hnew, hlength, hlast, hhead⟩ :=
    exists_periodic_occurrence_translation_with_neighbors w P u Q p t
      hperiod hword hP hQ hphase ht hfit
  have hP' : P' ≠ [] := by
    intro hz
    have hzero := congrArg List.length hz
    simp only [List.length_nil, hlength] at hzero
    omega
  have hQ' : Q' ≠ [] := by
    intro hz
    have hlen := congrArg List.length hnew
    simp only [hz, List.length_append, List.length_nil, hlength] at hlen
    omega
  have hwordA := ((isMaximalRankOccurrence_iff n s A (left ++ P) u
    (Q ++ right)).mp hmax).2.1
  have hnewA : A.toWord = (left ++ P') ++ u ++ (Q' ++ right) := by
    calc
      A.toWord = left ++ w ++ right := by
        simpa only [hword, List.append_assoc] using hwordA
      _ = (left ++ P') ++ u ++ (Q' ++ right) := by
        simp only [hnew, List.append_assoc]
  refine ⟨P', Q', hnew, hlength, hP', hQ', hlast, hhead, ?_, ?_⟩
  · apply hmax.of_same_neighbors m n hm hn hbound s hprev A A
      (left ++ P) u (Q ++ right) (left ++ P') (Q' ++ right) hnewA
    · simpa only [List.getLast?_append_of_ne_nil left hP,
        List.getLast?_append_of_ne_nil left hP'] using hlast
    · simpa only [List.head?_append_of_ne_nil Q hQ,
        List.head?_append_of_ne_nil Q' hQ'] using hhead
  · rw [List.length_append, hlength]

end BurnsideX.Proof
