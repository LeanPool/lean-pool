/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ContractionCost
public import LeanPool.BurnsideX.Proof.Semicanonical.FreeMiddleCost
public import LeanPool.BurnsideX.Proof.Turns.Unchanged
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # Actual decreasing turns in the positive Type-1 output case -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The entire Type-1 case gives an actual decreasing rank turn. A short
remaining power uses the free-middle estimate; a long one uses the proved
positive-contraction argument. -/
theorem exists_decreasing_unchanged_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : n + 15 ≤ k)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length) :
    ∃ B : FreeGroup (Fin m), IsRankTurn n r A B ∧
      rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  obtain ⟨B, hturn, _, _, hB⟩ := exists_unchanged_rank_turn_of_long_power n r (by omega) hr
    (hprev (r - 1) le_rfl) A hA L u R hmax a ha k b hdecomp hb hk
  refine ⟨B, hturn, ?_⟩
  let v := (List.replicate (k - n) a.toWord).flatten ++ b
  have hwordB : B.toWord = L ++ v ++ R := by simpa only [v, List.append_assoc] using hB
  have periodic (j : ℕ) : (List.replicate j a.toWord).flatten ++ b <+:
      (List.replicate (j + 1) a.toWord).flatten := by
    obtain ⟨t, ht⟩ := hb
    refine ⟨t, ?_⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    simpa only [List.append_assoc] using congrArg (fun w => (List.replicate j a.toWord).flatten ++
        w) ht
  have hu : u <+: (List.replicate (k + 1) a.toWord).flatten := by rw [hdecomp]; exact periodic k
  have hv : v <+: (List.replicate (k - n + 1) a.toWord).flatten := periodic (k - n)
  have hdelete : u = (List.replicate n a.toWord).flatten ++ v := by
    rw [hdecomp]
    change (List.replicate k a.toWord).flatten ++ b =
      (List.replicate n a.toWord).flatten ++ ((List.replicate (k - n) a.toWord).flatten ++ b)
    rw [← List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      show n + (k - n) = k by omega]
  by_cases hlong : 16 * a.toWord.length ≤ v.length
  · exact rankOccurrenceCost_decreases_of_long_literal_contraction m n hm hn hbound r hr hprev
      A B L u v R hmax hwordB a ha (k + 1) (k - n + 1) hu hv hdelete hlong
  · have hshort : v.length < 16 * a.toWord.length := by omega
    have hcounted : (78 : ℚ) * a.toWord.length ≤ u.length := by
      have hlen := congrArg List.length hdelete
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
      have hmul := Nat.mul_le_mul_right a.toWord.length (show 78 ≤ n by omega)
      have hcount : 78 * a.toWord.length ≤ u.length := by omega
      exact_mod_cast hcount
    have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
    apply rankOccurrenceCost_free_middle_decreases m n hm hn hbound r hr hprev A B L [] u [] R v
      (by simpa only [List.append_nil, List.nil_append, List.append_assoc] using hwordA)
      hwordB (by simpa only [List.append_nil, List.nil_append] using hmax)
      a ha (k + 1) hu hcounted hlarge
    exact not_rank_power_fortysix_in_short_fractional m n hm hn hbound r hr hprev
      a ha v (k - n + 1) hv.isInfix hshort

end BurnsideX.Proof
