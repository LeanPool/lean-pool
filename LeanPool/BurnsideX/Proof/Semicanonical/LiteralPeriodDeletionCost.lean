/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicShortMiddleTotalCost
public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicLongContractionCost
public import LeanPool.BurnsideX.ART.Word.PeriodicBlockDeletion
public import LeanPool.BurnsideX.ART.Word.PeriodCuts

/-! # Direct threshold-47 accounting at the two actual deletion cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A literal deletion of n copies of a current-rank period drops the
whole threshold-47 sum by more than n-440. Both displayed words must be
their actual reduced words. The maximal source occurrence, its aligned
root and the surviving word are constructed at the supplied deletion. -/
theorem occurrence_sum_decreases_of_literal_period_deletion (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L R : List (Fin m × Bool))
    (hwordA : A.toWord = L ++ (List.replicate n a.toWord).flatten ++ R)
    (hwordB : B.toWord = L ++ R) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47
      (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) +
        (n : ℚ) - 440 <
      ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
        (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length := by
  obtain ⟨L', u, R', b, J, hmax, hb, hu, hrootLen, hstart, hend, _hsub⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      A L (List.replicate n a.toWord).flatten R hwordA a ha n (List.prefix_refl _)
      (by simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id] using
          Nat.mul_le_mul_right a.toWord.length (show 16 ≤ n by omega))
  have hwordU := ((isMaximalRankOccurrence_iff n r A L' u R').mp hmax).2.1
  obtain ⟨S, T, hL, hR, hU⟩ := exists_pieces_of_literal_interval_containment
    A.toWord L (List.replicate n a.toWord).flatten R L' u R'
    hwordA hwordU hstart hend
  let v := S ++ T
  have hdeletedLen : (List.replicate n a.toWord).flatten.length = n * b.toWord.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hrootLen]
  have hdelete : u = (List.replicate n b.toWord).flatten ++ v := by
    have h := periodic_prefix_eq_copies_append_delete b.toWord S
      (List.replicate n a.toWord).flatten T J n
      (by simpa only [← hU] using hu) hdeletedLen
    simpa only [← hU, v, List.append_assoc] using h
  have hwordB' : B.toWord = L' ++ v ++ R' := by
    simpa only [hL, hR, v, List.append_assoc] using hwordB
  have hv : v <+: (List.replicate J b.toWord).flatten := by
    have h := prefix_rotated_period_after_cut b.toWord
      (List.replicate n b.toWord).flatten v J (by simpa only [← hdelete] using hu)
    have hrotate : b.toWord.rotate (List.replicate n b.toWord).flatten.length = b.toWord := by
      rw [PowerRemainder.length_flatten_replicate, Nat.mul_comm, List.rotate_length_mul]
    simpa only [hrotate] using h
  by_cases hshort : v.length < 16 * b.toWord.length
  · exact cyclic_occurrence_sum_decreases_of_short_literal_contraction
      m n hm hn hbound r hr hprev A B L' u v R' hmax hwordB' b hb J hu hdelete hshort
  · have hlong := cyclic_occurrence_sum_decreases_of_long_literal_contraction
      m n hm hn hbound r hr hprev A B L' u v R' hmax hwordB' b hb J J hu hv hdelete
      (le_of_not_gt hshort)
    linarith only [hlong]

end BurnsideX.Proof
