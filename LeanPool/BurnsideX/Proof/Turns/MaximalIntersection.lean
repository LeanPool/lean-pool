/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniformOverlap
public import LeanPool.BurnsideX.ART.Word.OccurrenceCrossing

/-! # The positioned intersection of distinct maximal rank occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Distinct maximal rank occurrences have an actual interval intersection
shorter than sixteen periods of either root, irrespective of their order. -/
theorem maximal_rank_occurrence_intersection_lt_sixteen (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S)
    (hne : ¬(L = M ∧ u = v ∧ R = S))
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten) :
    min (L.length + u.length) (M.length + v.length) - max L.length M.length < 16 * a.toWord.length ∧
      min (L.length + u.length) (M.length + v.length) - max L.length M.length < 16 *
          b.toWord.length := by
  have oriented (L u R M v S : List (Fin m × Bool))
      (huMax : IsMaximalRankOccurrence n r A L u R)
      (hvMax : IsMaximalRankOccurrence n r A M v S)
      (hne : ¬(L = M ∧ u = v ∧ R = S))
      (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
      (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
      (hv : v <+: (List.replicate J b.toWord).flatten) (hstart : L.length ≤ M.length) :
      min (L.length + u.length) (M.length + v.length) - M.length < 16 * a.toWord.length ∧
        min (L.length + u.length) (M.length + v.length) - M.length < 16 * b.toWord.length := by
    by_cases hend : M.length + v.length ≤ L.length + u.length
    · exact False.elim (hne (huMax.eq_of_interval_containment A L u R M v S hvMax hstart hend))
    · by_cases hmeet : M.length ≤ L.length + u.length
      · have hwu := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
        have hwv := ((isMaximalRankOccurrence_iff n r A M v S).mp hvMax).2.1
        obtain ⟨s, c, t, hM, hU, hV, hR⟩ := exists_pieces_of_crossing_literal_intervals
          A.toWord L u R M v S hwu hwv hstart (by omega) hmeet
        have hMlen := congrArg List.length hM
        have hUlen := congrArg List.length hU
        have hVlen := congrArg List.length hV
        simp only [List.length_append] at hMlen hUlen hVlen
        have ht : t ≠ [] := by
          intro hzero
          have htz : t.length = 0 := by rw [hzero]; rfl
          omega
        have hmax' : IsMaximalRankOccurrence n r A L (s ++ c) (t ++ S) := by
          simpa only [hU, hR] using huMax
        have hbound' := hmax'.overlap_lt_sixteen_both m n hm hn hbound r hprev
          A L s c t S a b ha hb K J (by simpa only [← hU] using hu)
            (by simpa only [← hV] using hv) ht
        constructor <;> omega
      · have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
          (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
            (FreeGroup.toWord_eq_nil_iff.mp h))
        have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
          (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
            (FreeGroup.toWord_eq_nil_iff.mp h))
        constructor <;> omega
  by_cases hstart : L.length ≤ M.length
  · have h := oriented L u R M v S huMax hvMax hne a b ha hb K J hu hv hstart
    simpa only [max_eq_right hstart] using h
  · have h := oriented M v S L u R hvMax huMax
      (fun h => hne ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩) b a hb ha J K hv hu (by omega)
    simpa only [min_comm (M.length + v.length), max_eq_left (show M.length ≤ L.length by omega)]
      using And.intro h.2 h.1

end BurnsideX.Proof
