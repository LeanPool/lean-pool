/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicBoundaryTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.ThresholdCostPartition
public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicNoncentralSurcharge
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection

/-! # Threshold-47 accounting with an actual surviving central occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Charge the entire surviving central occurrence and less than 156 for
all other affected occurrences. The central item need not meet the counting
threshold; in that case charging its full nonnegative weight is harmless. -/
theorem cyclic_occurrence_sum_retained_middle_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P D u E S X v Y L₀ v₀ R₀ : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ D ++ u ++ E ++ S)
    (hwordB : B.toWord = P ++ X ++ v ++ Y ++ S)
    (hturned : IsMaximalRankOccurrence n r A (P ++ D) u (E ++ S))
    (hcentral : IsMaximalRankOccurrence n r B L₀ v₀ R₀)
    (a c d : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r) (hd : d ^ n ∈ relators n r)
    (Ka Kc Kd : ℕ)
    (hu : u <+: (List.replicate Ka a.toWord).flatten)
    (hv₀ : v₀ <+: (List.replicate Kc c.toWord).flatten)
    (hv : v <+: (List.replicate Kd d.toWord).flatten)
    (hcounted : (47 : ℚ) * a.toWord.length ≤ u.length)
    (hv₀long : 16 * c.toWord.length ≤ v₀.length)
    (hvlong : 16 * d.toWord.length ≤ v.length)
    (hstart : L₀.length ≤ P.length + X.length)
    (hend : P.length + X.length + v.length ≤ L₀.length + v₀.length)
    (hX : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: X)
    (hY : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: Y) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + (u.length : ℚ) /
          a.toWord.length <
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + ((v₀.length : ℚ) /
          c.toWord.length + 156) := by
  classical
  let Occ := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m)
  let Q := X ++ v ++ Y
  let weight (p : Occ) : ℚ := (p.1.2.1.length : ℚ) / p.2.toWord.length
  let fresh := (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47
      (by norm_num)).toFinset.filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length)
  let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
      (by norm_num)).toFinset.filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + (D ++ u ++
        E).length)
  let central : Occ := ((L₀, v₀, R₀), c)
  let selected := fresh.erase central
  have hwB : B.toWord = P ++ Q ++ S := by simpa only [Q, List.append_assoc] using hwordB
  have hsub : selected ⊆ fresh := Finset.erase_subset _ _
  obtain ⟨cx, cz, hcharges, _houtside, hbudget⟩ := exists_cyclic_boundary_transport_budget m n hm
      hn hbound r hr hprev
    A B P D u E S Q hwordA hwB hturned a ha Ka hu hcounted selected hsub
  have hdata (p : Occ) (hp : p ∈ selected) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47 (by norm_num)).mem_toFinset.mp
      (Finset.mem_filter.mp (hsub hp)).1
  have hpos (p : Occ) (hp : p ∈ selected) := (Finset.mem_filter.mp (hsub hp)).2
  have hgeometry (p : Occ) (hp : p ∈ selected) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) - max p.1.1.length P.length <
        31 * p.2.toWord.length ∧
      ¬(p.1.1.length ≤ P.length ∧ P.length + Q.length ≤ p.1.1.length + p.1.2.1.length) := by
    obtain ⟨hmax, hb, J, hperiod, _⟩ := hdata p hp
    have hne : ¬(p.1.1 = L₀ ∧ p.1.2.1 = v₀ ∧ p.1.2.2 = R₀) := by
      intro hsame
      have hpperiod : v₀ <+: (List.replicate J p.2.toWord).flatten := by
        simpa only [hsame.2.1] using hperiod
      have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr c p.2 hc hb v₀ Kc J
        hv₀ hpperiod hv₀long
      have heq : p = central := Prod.ext (Prod.ext hsame.1 (Prod.ext hsame.2.1 hsame.2.2))
          hroot.symm
      exact (Finset.mem_erase.mp hp).1 heq
    have h := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
      B P X v Y S p.1.1 p.1.2.1 p.1.2.2 L₀ v₀ R₀ hwordB hmax hcentral hne
        d p.2 hd hb Kd J hv hperiod hvlong hstart hend hX hY
    simpa only [Q, List.length_append, Nat.add_assoc] using h
  have hS := nonspanning_cyclic_boundary_surcharge_lt_156 m n hm hn hbound r hr hprev B
    P.length (P.length + Q.length) selected hdata hpos hgeometry cx cz hcharges
  have hselectedBudget : selected.sum weight + (u.length : ℚ) / a.toWord.length < old.sum weight +
      156 :=
    hbudget.trans_lt (add_lt_add_of_le_of_lt (le_refl (old.sum weight)) hS)
  have hsum : fresh.sum weight ≤ selected.sum weight + weight central := by
    by_cases hmem : central ∈ fresh
    · exact (Finset.sum_erase_add fresh weight hmem).symm.le
    · change fresh.sum weight ≤ (fresh.erase central).sum weight + weight central
      rw [Finset.erase_eq_of_notMem hmem]
      exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hboundary : fresh.sum weight + (u.length : ℚ) / a.toWord.length <
      old.sum weight + (weight central + 156) := by
    calc
      _ ≤ (selected.sum weight + weight central) + (u.length : ℚ) / a.toWord.length :=
        add_le_add hsum le_rfl
      _ = (selected.sum weight + (u.length : ℚ) / a.toWord.length) + weight
          central := add_right_comm _ _ _
      _ < (old.sum weight + 156) + weight central := add_lt_add_of_lt_of_le hselectedBudget le_rfl
      _ = old.sum weight + (weight central + 156) :=
        (add_assoc _ _ _).trans (congrArg (fun x : ℚ => old.sum weight + x) (add_comm _ _))
  exact occurrence_sum_lt_of_affected_bound_at_least m n hm hn hbound r hr hprev 47 (by norm_num)
      A B P (D ++ u ++ E) Q S
    (by simpa only [List.append_assoc] using hwordA) hwB ((u.length : ℚ) / a.toWord.length)
      (weight central + 156) hboundary

end BurnsideX.Proof
