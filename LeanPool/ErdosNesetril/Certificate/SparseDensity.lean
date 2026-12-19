/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.SparseSum
public import LeanPool.ErdosNesetril.Certificate.CanonicalKey
public import Mathlib.Data.Rat.Cast.Order

/-! Interpret sparse canonical coefficient tables against a real density
vector. The key encoding is injective on Pattern. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- Combine rational terms with the same serialized canonical key. -/
def accumulatePatterns (terms : List (Pattern × ℚ)) : Std.HashMap PatternKey ℚ :=
  (terms.map fun (k, q) => (serialize k, q)).foldl addSparseTerm ∅

/-- The sparse table gives the same linear form as the list of labelled terms. -/
theorem dot_accumulatePatterns (terms : List (Pattern × ℚ)) (t : Pattern → ℝ) :
    (∑ K : Pattern, ((accumulatePatterns terms).getD (serialize K) 0 : ℝ) * t K) =
      (terms.map fun (K, q) => (q : ℝ) * t K).sum := by
  induction terms with
  | nil => simp [accumulatePatterns]
  | cons p ps ih =>
    obtain ⟨key, q⟩ := p
    let coeff (x : Pattern) :=
      (if key = x then (q : ℝ) * t x else 0)
    have localAdd (K : Pattern) :
        (((accumulatePatterns ((key, q) :: ps)).getD (serialize K) 0 : ℚ) : ℝ) * t K =
          coeff K + ((accumulatePatterns ps).getD (serialize K) 0 : ℝ) * t K := by
      have hall :
          (accumulatePatterns ((key, q) :: ps)).getD (serialize K) 0 =
            (if key = K then q else 0) + (accumulatePatterns ps).getD (serialize K) 0 := by
        simp only [accumulatePatterns, getD_sparseSum, List.map_cons, sparseCoefficient,
          List.sum_cons, serialize_injective.eq_iff]
      rw [hall, Rat.cast_add, add_mul]
      by_cases h : key = K <;> simp [coeff, h]
    calc
      _ = ∑ K : Pattern, (coeff K + ((accumulatePatterns ps).getD (serialize K) 0 : ℝ) * t K) :=
        Finset.sum_congr rfl fun K _ => localAdd K
      _ = _ := by
        rw [Finset.sum_add_distrib, ih]
        have hcoeff : (∑ K, coeff K) = (q : ℝ) * t key := by
          unfold coeff
          exact Finset.sum_ite_eq Finset.univ key (fun K => (q : ℝ) * t K) |>.trans (by simp)
        rw [hcoeff]
        rfl


end EN.Certificate
