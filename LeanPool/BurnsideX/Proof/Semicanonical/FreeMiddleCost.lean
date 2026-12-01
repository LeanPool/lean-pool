/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CostPartition
public import LeanPool.BurnsideX.Proof.Semicanonical.FreeMiddleSurcharge
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundaryTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.GreedyArithmetic

/-! # Complete cost accounting for a power-free replacement middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Replacing a counted maximal occurrence and adjacent discarded contexts
by a 46-free middle loses its full weight, up to a surcharge strictly below
280. All old credits and their disjointness are constructed in the proof. -/
theorem rankOccurrenceCost_free_middle_bound (m n : ℕ)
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
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q) :
    rankOccurrenceCost n r B + (u.length : ℚ) / a.toWord.length <
      rankOccurrenceCost n r A + 280 := by
  classical
  let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
  let fresh := (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 78
      (by norm_num)).toFinset.filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length)
  let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
      (by norm_num)).toFinset.filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + (D ++ u ++
        E).length)
  obtain ⟨cx, cz, hcharges, hbudget⟩ := exists_boundary_transport_budget m n hm hn hbound r hr hprev
    A B P D u E S Q hwordA hwordB hturned a ha K hu hcounted fresh (Finset.Subset.refl _)
  have hdata (p) (hp : p ∈ fresh) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 78 (by norm_num)).mem_toFinset.mp
      (Finset.mem_filter.mp hp).1
  have hpos (p) (hp : p ∈ fresh) := (Finset.mem_filter.mp hp).2
  have hS := free_middle_boundary_surcharge_lt m n hm hn hbound r hr hprev B P Q S hwordB
    hfree fresh hdata hpos cx cz hcharges
  have hboundary : fresh.sum weight + (u.length : ℚ) / a.toWord.length < old.sum weight + 280 :=
    hbudget.trans_lt (add_lt_add_of_le_of_lt (le_refl (old.sum weight)) hS)
  exact rankOccurrenceCost_lt_of_affected_bound m n hm hn hbound r hr hprev A B P (D ++ u ++ E) Q S
    (by simpa only [List.append_assoc] using hwordA) hwordB ((u.length : ℚ) / a.toWord.length) 280
        hboundary

/-- The free-middle geometric case supplies the actual unit cost drop used
by greedy termination. -/
theorem rankOccurrenceCost_free_middle_decreases (m n : ℕ)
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
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q) :
    rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  exact greedy_free_middle_drop n hbound ((u.length : ℚ) / a.toWord.length)
    (rankOccurrenceCost n r A) (rankOccurrenceCost n r B) hlarge
    (rankOccurrenceCost_free_middle_bound m n hm hn hbound r hr hprev A B P D u E S Q
      hwordA hwordB hturned a ha K hu hcounted hfree)

end BurnsideX.Proof
