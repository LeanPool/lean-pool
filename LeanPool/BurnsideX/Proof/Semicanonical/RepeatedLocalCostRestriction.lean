/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ThresholdCostRestriction
public import LeanPool.BurnsideX.Proof.Semicanonical.FractionalIntervalIntersectionMass

/-! # Actual repeated literal blocks give a lower bound for ambient cost -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Count each literal repeated block at its actual position. Restriction
injectivity and the existing positioned mass partition prevent double credits. -/
theorem repeated_local_rank_occurrence_cost_le_global_cost (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℚ) (hthreshold : 16 ≤ threshold)
    (A B : FreeGroup (Fin m)) (P R : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N B.toWord).flatten ++ R) :
    (N : ℚ) * (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      threshold hthreshold).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤
    ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      threshold hthreshold).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length := by
  classical
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold hthreshold).toFinset
  let localCost : ℚ := ∑ p ∈ family B, (p.1.2.1.length : ℚ) / p.2.toWord.length
  let mass (S T : List (Fin m × Bool)) : ℚ :=
    ∑ p ∈ family A,
      ((min (p.1.1.length + p.1.2.1.length) (S.length + T.length) -
        max p.1.1.length S.length : ℕ) : ℚ) / p.2.toWord.length
  have hRepeated (k : ℕ) (S T : List (Fin m × Bool))
      (hActual : A.toWord = S ++ (List.replicate k B.toWord).flatten ++ T) :
      (k : ℚ) * localCost ≤ mass S (List.replicate k B.toWord).flatten := by
    induction k generalizing S T with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg (fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    | succ k ih =>
      have hHead := rank_occurrence_cost_le_global_intersection_mass
        m n hm hn hbound r hr hprev threshold hthreshold A B S
        ((List.replicate k B.toWord).flatten ++ T) (by
          simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using hActual)
      change localCost ≤ mass S B.toWord at hHead
      have hRest := ih (S ++ B.toWord) T (by
        simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using hActual)
      have hSplit := occurrence_intersection_mass_append S B.toWord
        (List.replicate k B.toWord).flatten (family A)
      change mass S (B.toWord ++ (List.replicate k B.toWord).flatten) =
        mass S B.toWord + mass (S ++ B.toWord) (List.replicate k B.toWord).flatten at hSplit
      simp only [List.replicate_succ, List.flatten_cons]
      calc
        ((k + 1 : ℕ) : ℚ) * localCost = localCost + (k : ℚ) * localCost := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ mass S B.toWord + mass (S ++ B.toWord) (List.replicate k B.toWord).flatten :=
          add_le_add hHead hRest
        _ = _ := hSplit.symm
  change (N : ℚ) * localCost ≤ ∑ p ∈ family A, (p.1.2.1.length : ℚ) / p.2.toWord.length
  apply (hRepeated N P R hword).trans
  apply Finset.sum_le_sum
  intro p _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (by omega)

end BurnsideX.Proof
