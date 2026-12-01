/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection

/-! # Ordered maximal intervals and their endpoint bounds -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Starts and ends have the same strict order, since maximal occurrences
cannot properly contain one another. -/
theorem IsMaximalRankOccurrence.end_lt_of_start_lt {m n r : ℕ}
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (hu : IsMaximalRankOccurrence n r A L u R) (hv : IsMaximalRankOccurrence n r A M v S)
    (hstart : L.length < M.length) : L.length + u.length < M.length + v.length := by
  by_contra hnot
  obtain ⟨heq, _, _⟩ := hu.eq_of_interval_containment A L u R M v S hv (by omega) (by omega)
  have hlen := congrArg List.length heq
  omega

/-- The converse strict ordering follows from the same non-nesting law. -/
theorem IsMaximalRankOccurrence.start_lt_of_end_lt {m n r : ℕ}
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (hu : IsMaximalRankOccurrence n r A L u R) (hv : IsMaximalRankOccurrence n r A M v S)
    (hend : L.length + u.length < M.length + v.length) : L.length < M.length := by
  by_contra hnot
  obtain ⟨heq, hueq, _⟩ := hv.eq_of_interval_containment A M v S L u R hu (by omega) hend.le
  have hL := congrArg List.length heq
  have hU := congrArg List.length hueq
  omega

/-- The end of an earlier maximal interval lies no farther than sixteen
periods past the later start, measured in either occurrence's period. This
also covers disjoint occurrences. -/
theorem IsMaximalRankOccurrence.end_le_start_add_sixteen (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (hu : IsMaximalRankOccurrence n r A L u R) (hv : IsMaximalRankOccurrence n r A M v S)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hp : u <+: (List.replicate K a.toWord).flatten)
    (hq : v <+: (List.replicate J b.toWord).flatten) (hstart : L.length < M.length) :
    L.length + u.length ≤ M.length + 16 * a.toWord.length ∧
      L.length + u.length ≤ M.length + 16 * b.toWord.length := by
  have hend := hu.end_lt_of_start_lt A L u R M v S hv hstart
  have hne : ¬(L = M ∧ u = v ∧ R = S) := by
    intro h; have hlen := congrArg List.length h.1; omega
  have h := maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    A L u R M v S hu hv hne a b ha hb K J hp hq
  simp only [min_eq_left hend.le, max_eq_right hstart.le] at h
  constructor <;> omega

end BurnsideX.Proof
