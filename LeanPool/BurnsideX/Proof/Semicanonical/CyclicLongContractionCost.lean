/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicRetainedMiddleCost
public import Mathlib.Tactic.Linarith
public import LeanPool.BurnsideX.Proof.Turns.ContractionMaximality

/-! # The actual threshold-47 drop of a long literal contraction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Deleting n whole periods from an actual designated maximal occurrence
with at least sixteen periods remaining drops the threshold-47 sum by more
than n-156. The central word and both actual cuts are retained. -/
theorem cyclic_occurrence_sum_decreases_of_long_literal_contraction (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u v R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hwordB : B.toWord = L ++ v ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K J : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J a.toWord).flatten)
    (hdelete : u = (List.replicate n a.toWord).flatten ++ v)
    (hlong : 16 * a.toWord.length ≤ v.length) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + (n : ℚ) - 156 <
          (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) := by
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hlen := congrArg List.length hdelete
  simp only [List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
  have hprefix : v <+: u :=
    List.prefix_of_prefix_length_le
      (hv.trans (flatten_replicate_prefix a.toWord (le_max_right K J)))
      (hu.trans (flatten_replicate_prefix a.toWord (le_max_left K J))) (by omega)
  have hnewmax := hmax.of_periodic_prefix_contraction m n hm hn hbound r hr hprev
    A B L u v R hwordB a ha J n hv hprefix hdelete hlong
  have hcounted : (47 : ℚ) * a.toWord.length ≤ u.length := by
    have hmul := Nat.mul_le_mul_right a.toWord.length (show 47 ≤ n by omega)
    have hcount : 47 * a.toWord.length ≤ u.length := by omega
    exact_mod_cast hcount
  have hnil : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: ([] : List (Fin m × Bool)) := by
    intro b hb hsub
    have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
    have hsize := hsub.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, List.length_nil] at hsize
    omega
  have hcost := cyclic_occurrence_sum_retained_middle_bound m n hm hn hbound r hr hprev A B
    L [] u [] R [] v [] L v R
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hwordA)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hwordB)
    (by simpa only [List.append_nil, List.nil_append] using hmax)
    hnewmax a a a ha ha ha K J J hu hv hv hcounted hlong hlong
    (by simp only [List.length_nil, Nat.add_zero]; exact le_rfl)
    (by simp only [List.length_nil, Nat.add_zero]; exact le_rfl) hnil hnil
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hcast : (u.length : ℚ) = (n : ℚ) * a.toWord.length + v.length := by exact_mod_cast hlen
  have hdiff : (u.length : ℚ) / a.toWord.length - (v.length : ℚ) / a.toWord.length = (n : ℚ) := by
    rw [← sub_div, hcast, add_sub_cancel_right, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr
        (by omega))]
  linarith only [hcost, hdiff]

end BurnsideX.Proof
