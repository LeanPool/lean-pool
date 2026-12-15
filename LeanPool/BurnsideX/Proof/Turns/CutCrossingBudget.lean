/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection
public import LeanPool.BurnsideX.ART.Word.LongIntervalCut

/-! # At most two long maximal occurrences cross a fixed word cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual threshold-47 family has at most two members crossing any
fixed cut. Distinct positions are counted separately; the aligned root is
unique at each long maximal occurrence. This is the boundary multiplicity
step in the cyclic finite-sum comparison. -/
theorem maximal_long_occurrences_crossing_card_le_two (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (cut : ℕ) :
    (((finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
      (by norm_num)).toFinset).filter (fun p =>
        p.1.1.length < cut ∧ cut < p.1.1.length + p.1.2.1.length)).card ≤ 2 := by
  classical
  let S := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
    (by norm_num)).toFinset
  have hmem (p) (hp : p ∈ S) :
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
        ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length := by
    exact (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
      (by norm_num)).mem_toFinset.mp hp
  have hposition (p q) (hp : p ∈ S) (hq : q ∈ S)
      (hstart : p.1.1.length = q.1.1.length) : p = q := by
    obtain ⟨hpmax, hprel, K, hpperiod, hplong⟩ := hmem p hp
    obtain ⟨hqmax, hqrel, J, hqperiod, _⟩ := hmem q hq
    have hmark : p.1 = q.1 := maximalRankOccurrence_start_injOn n r A hpmax hqmax hstart
    have h16 : 16 * p.2.toWord.length ≤ p.1.2.1.length := by
      have h47 : 47 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hplong
      omega
    have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr p.2 q.2 hprel hqrel
      p.1.2.1 K J hpperiod (by simpa only [hmark] using hqperiod) h16
    exact Prod.ext hmark hroot
  apply long_intervals_crossing_card_le_two S (fun p => p.1.1.length)
    (fun p => p.1.2.1.length) (fun p => p.2.toWord.length) cut
  · exact fun p hp q hq hstart => hposition p q hp hq hstart
  · intro p hp q hq hstart
    by_contra hend
    have hmark := (hmem p hp).1.eq_of_interval_containment A p.1.1 p.1.2.1 p.1.2.2
      q.1.1 q.1.2.1 q.1.2.2 (hmem q hq).1 hstart.le (by omega)
    have hlen := congrArg List.length hmark.1
    omega
  · intro p hp
    have h := (hmem p hp).2.2.choose_spec.2
    have h47 : 47 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast h
    omega
  · intro p hp q hq hne
    obtain ⟨hpmax, hprel, K, hpperiod, _⟩ := hmem p hp
    obtain ⟨hqmax, hqrel, J, hqperiod, _⟩ := hmem q hq
    have hmarks : ¬(p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.1.2.2) := by
      intro heq
      exact hne (hposition p q hp hq (congrArg List.length heq.1))
    exact (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr
      hprev A p.1.1 p.1.2.1 p.1.2.2 q.1.1 q.1.2.1 q.1.2.2 hpmax hqmax hmarks
        p.2 q.2 hprel hqrel K J hpperiod hqperiod).2

end BurnsideX.Proof
