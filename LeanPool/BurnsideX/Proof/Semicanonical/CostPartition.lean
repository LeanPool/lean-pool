/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.InteriorCost

/-! # Separating unchanged interiors from the affected cost -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The total cost splits exactly into the two strict outside interiors
and the occurrences touching the closed interval of the replacement middle. -/
theorem rankOccurrenceCost_eq_interior_add_affected {m : ℕ} (n r : ℕ)
    (hn : 16 ≤ n) (hr : 0 < r) (A : FreeGroup (Fin m))
    (P Q R : List (Fin m × Bool)) (hword : A.toWord = P ++ Q ++ R) :
    let family := (finite_maximal_rank_occurrences_at_least n r hn hr A 78 (by norm_num)).toFinset
    let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
    rankOccurrenceCost n r A =
      (family.filter (fun p => p.1.1.length + p.1.2.1.length < P.length)).sum weight +
      (family.filter (fun p => p.1.2.1.length + p.1.2.2.length < R.length)).sum weight +
      (family.filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + Q.length)).sum weight := by
  classical
  intro family weight
  rw [rankOccurrenceCost_eq_sum n r hn hr A]
  change family.sum weight = _
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hmax := ((finite_maximal_rank_occurrences_at_least n r hn hr A 78
    (by norm_num)).mem_toFinset.mp hp).1
  have hw := ((isMaximalRankOccurrence_iff n r A p.1.1 p.1.2.1 p.1.2.2).mp hmax).2.1
  have htotal := congrArg List.length (hw.symm.trans hword)
  simp only [List.length_append] at htotal
  by_cases hleft : p.1.1.length + p.1.2.1.length < P.length
  · have hright : ¬p.1.2.1.length + p.1.2.2.length < R.length := by omega
    have hmiddle : ¬(P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + Q.length) := by omega
    simp only [ite_eq_left hleft, ite_eq_right hright, ite_eq_right hmiddle, add_zero, weight]
  · by_cases hright : p.1.2.1.length + p.1.2.2.length < R.length
    · have hmiddle : ¬(P.length ≤ p.1.1.length + p.1.2.1.length ∧
          p.1.1.length ≤ P.length + Q.length) := by omega
      simp only [ite_eq_right hleft, ite_eq_left hright, ite_eq_right hmiddle, zero_add, add_zero,
          weight]
    · have hmiddle : P.length ≤ p.1.1.length + p.1.2.1.length ∧
          p.1.1.length ≤ P.length + Q.length := by omega
      simp only [ite_eq_right hleft, ite_eq_right hright, ite_eq_left hmiddle, zero_add, weight]

/-- An affected-cost estimate extends to the total cost because both strict
outside interiors have equal full contributions. -/
theorem rankOccurrenceCost_lt_of_affected_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P T Q S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T ++ S) (hwordB : B.toWord = P ++ Q ++ S)
    (removed bound : ℚ)
    (hbudget :
      let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
      let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
          (by norm_num)).toFinset.filter
        (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + T.length)
      let fresh := (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 78
          (by norm_num)).toFinset.filter
        (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length)
      fresh.sum weight + removed < old.sum weight + bound) :
    rankOccurrenceCost n r B + removed < rankOccurrenceCost n r A + bound := by
  classical
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C 78 (by norm_num)).toFinset
  let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
  let affected (C : FreeGroup (Fin m)) (V : List (Fin m × Bool)) := (family C).filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + V.length)
  let pre (C : FreeGroup (Fin m)) :=
    ((family C).filter (fun p => p.1.1.length + p.1.2.1.length < P.length)).sum weight
  let suf (C : FreeGroup (Fin m)) :=
    ((family C).filter (fun p => p.1.2.1.length + p.1.2.2.length < S.length)).sum weight
  have hpartA := rankOccurrenceCost_eq_interior_add_affected n r (by omega) hr A P T S hwordA
  have hpartB := rankOccurrenceCost_eq_interior_add_affected n r (by omega) hr B P Q S hwordB
  change rankOccurrenceCost n r A = pre A + suf A + (affected A T).sum weight at hpartA
  change rankOccurrenceCost n r B = pre B + suf B + (affected B Q).sum weight at hpartB
  have hpre : pre A = pre B := prefix_interior_occurrence_sum_eq m n hm hn hbound r hr hprev A B P
    (T ++ S) (Q ++ S) (by simpa only [List.append_assoc] using hwordA)
      (by simpa only [List.append_assoc] using hwordB)
  have hsuf : suf A = suf B := suffix_interior_occurrence_sum_eq m n hm hn hbound r hr hprev A B
    (P ++ T) (P ++ Q) S hwordA hwordB
  change (affected B Q).sum weight + removed < (affected A T).sum weight + bound at hbudget
  clear_value pre suf affected weight family
  have hI : pre A + suf A = pre B + suf B := congrArg₂ (fun x y : ℚ => x + y) hpre hsuf
  have hleft : rankOccurrenceCost n r B + removed =
      pre B + suf B + ((affected B Q).sum weight + removed) :=
    (congrArg (fun x : ℚ => x + removed) hpartB).trans (add_assoc _ _ _)
  have hright : pre B + suf B + ((affected A T).sum weight + bound) =
      rankOccurrenceCost n r A + bound :=
    (congrArg (fun x : ℚ => x + ((affected A T).sum weight + bound)) hI.symm).trans
      ((add_assoc _ _ _).symm.trans (congrArg (fun x : ℚ => x + bound) hpartA.symm))
  exact hleft.trans_lt
    ((add_lt_add_of_le_of_lt (le_refl (pre B + suf B)) hbudget).trans_eq hright)

end BurnsideX.Proof
