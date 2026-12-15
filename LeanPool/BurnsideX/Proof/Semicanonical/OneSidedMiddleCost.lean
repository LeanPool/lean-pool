/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundaryTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CostPartition
public import LeanPool.BurnsideX.Proof.Semicanonical.NoncentralSurcharge
public import LeanPool.BurnsideX.Proof.Semicanonical.GreedyArithmetic
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection

/-! # Cost decrease for a bounded middle with one-sided affected occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A q-free middle with q≤62 gives unit decrease if every affected maximal
occurrence has zero outside trace on at least one side. Credits include all
affected occurrences, so arbitrary mergers with old long prefixes are covered. -/
theorem rankOccurrenceCost_one_sided_middle_decreases (m n : ℕ)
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
    (q : ℕ) (hqpos : 0 < q) (hq : q ≤ 62)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (hside : ∀ L v R : List (Fin m × Bool), IsMaximalRankOccurrence n r B L v R →
      P.length ≤ L.length ∨ L.length + v.length ≤ P.length + Q.length) :
    rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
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
  have hgeometry (p) (hp : p ∈ fresh) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) - max p.1.1.length P.length <
        q * p.2.toWord.length ∧
      (P.length ≤ p.1.1.length ∨ p.1.1.length + p.1.2.1.length ≤ P.length + Q.length) := by
    obtain ⟨hmax, hb, J, hperiod, _⟩ := hdata p hp
    have hw := ((isMaximalRankOccurrence_iff n r B p.1.1 p.1.2.1 p.1.2.2).mp hmax).2.1
    exact ⟨rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev p.2 hb J q hqpos
      B.toWord p.1.1 p.1.2.1 p.1.2.2 P Q S hw hwordB hperiod hfree,
      hside _ _ _ hmax⟩
  have hS := one_sided_boundary_surcharge_lt m n hm hn hbound r hr hprev B
    P.length (P.length + Q.length) q (Nat.le_add_right _ _) hq fresh hdata hpos hgeometry cx cz
        hcharges
  have hSbound : (2 : ℚ) * (78 + q) ≤ 280 := by
    calc
      (2 : ℚ) * (78 + q) ≤ 2 * (78 + 62) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr hq)) (by norm_num)
      _ = 280 := by norm_num
  have hboundary : fresh.sum weight + (u.length : ℚ) / a.toWord.length < old.sum weight + 280 :=
    hbudget.trans_lt ((add_lt_add_of_le_of_lt (le_refl (old.sum weight)) hS).trans_le
      (add_le_add le_rfl hSbound))
  have hcost := rankOccurrenceCost_lt_of_affected_bound m n hm hn hbound r hr hprev A B P
    (D ++ u ++ E) Q S (by simpa only [List.append_assoc] using hwordA) hwordB
      ((u.length : ℚ) / a.toWord.length) 280 hboundary
  exact greedy_free_middle_drop n hbound ((u.length : ℚ) / a.toWord.length)
    (rankOccurrenceCost n r A) (rankOccurrenceCost n r B) hlarge hcost

end BurnsideX.Proof
