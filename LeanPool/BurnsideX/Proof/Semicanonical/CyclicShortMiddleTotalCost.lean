/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicShortMiddleCost
public import LeanPool.BurnsideX.Proof.Semicanonical.ThresholdCostPartition
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle
public import Mathlib.Tactic.Linarith

/-! # Whole threshold-47 cost bounds for short literal contractions -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Unchanged prefix and suffix interiors carry the affected estimate to
the whole literal threshold-47 sum. -/
theorem cyclic_occurrence_sum_short_middle_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P D u E S Q : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ D ++ u ++ E ++ S)
    (hwordB : B.toWord = P ++ Q ++ S)
    (hturned : IsMaximalRankOccurrence n r A (P ++ D) u (E ++ S))
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hcounted : (47 : ℚ) * a.toWord.length ≤ u.length)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 16 b.toWord).flatten <:+: Q) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + (u.length : ℚ) /
          a.toWord.length <
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + 440 := by
  have hbudget := cyclic_affected_cost_bound_of_sixteen_free_middle
    m n hm hn hbound r hr hprev A B P D u E S Q hwordA hwordB hturned a ha K hu hcounted hfree
  exact occurrence_sum_lt_of_affected_bound_at_least m n hm hn hbound r hr hprev
    47 (by norm_num) A B P (D ++ u ++ E) Q S
    (by simpa only [List.append_assoc] using hwordA) hwordB
    ((u.length : ℚ) / a.toWord.length) 440 hbudget

/-- Delete n periods from one designated maximal occurrence. When the
literal remainder is shorter than sixteen periods, the full threshold-47
cost drops by more than n-440, without a rotation allowance. -/
theorem cyclic_occurrence_sum_decreases_of_short_literal_contraction (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u v R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hwordB : B.toWord = L ++ v ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hdelete : u = (List.replicate n a.toWord).flatten ++ v)
    (hshort : v.length < 16 * a.toWord.length) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + (n : ℚ) - 440 <
          (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) := by
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hlen := congrArg List.length hdelete
  simp only [List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
  have hcounted : (47 : ℚ) * a.toWord.length ≤ u.length := by
    have hmul := Nat.mul_le_mul_right a.toWord.length (show 47 ≤ n by omega)
    have hcount : 47 * a.toWord.length ≤ u.length := by omega
    exact_mod_cast hcount
  have hv : v <:+: (List.replicate K a.toWord).flatten :=
    (show v <:+: u from ⟨(List.replicate n a.toWord).flatten, [], by
      simpa only [List.append_nil] using hdelete.symm⟩).trans hu.isInfix
  have hfree := not_rank_power_sixteen_in_short_fractional m n hm hn hbound r hr hprev
    a ha v K hv hshort
  have hbudget := cyclic_occurrence_sum_short_middle_bound m n hm hn hbound r hr hprev
    A B L [] u [] R v
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hwordA)
    hwordB (by simpa only [List.append_nil, List.nil_append] using hmax)
    a ha K hu hcounted hfree
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hremoved : (n : ℚ) ≤ (u.length : ℚ) / a.toWord.length := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hapos)).mpr
    exact_mod_cast (show n * a.toWord.length ≤ u.length by omega)
  linarith only [hbudget, hremoved]

end BurnsideX.Proof
