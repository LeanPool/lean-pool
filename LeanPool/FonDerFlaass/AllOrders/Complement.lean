/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Construction

/-! # Complement -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

open scoped Classical in
/-- The triples on `Fin N` that fail the Fon-Der-Flaass selection rule. -/
def complement (N : ℕ) (G : Fin N → Fin N → Prop) : Finset (Finset (Fin N)) :=
  (univ.powersetCard 3).filter (fun e => ¬ Fdf.globalGood G e)

open scoped Classical in
theorem fdf_add_complement_card (N : ℕ) (G : Fin N → Fin N → Prop) :
    (FDF N G).card + (complement N G).card = N.choose 3 := by
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N)).powersetCard 3) (Fdf.globalGood G)
  simpa [FDF, Fdf.globalFDF, complement, card_powersetCard] using h

open scoped Classical in
theorem fdfExactBound_le_choose (N : ℕ) : fdfExactBound N ≤ N.choose 3 := by
  have h := fdf_add_complement_card N (balanced N)
  rw [balanced_card_half] at h
  omega

open scoped Classical in
theorem fdfExactBound_add_turan34ExactLowerBound (N : ℕ) :
    fdfExactBound N + turan34ExactLowerBound N = N.choose 3 := by
  have h := fdfExactBound_le_choose N
  unfold turan34ExactLowerBound
  omega

open scoped Classical in
theorem complement_lower_iff (N : ℕ) (G : Fin N → Fin N → Prop) :
    turan34ExactLowerBound N ≤ (complement N G).card ↔
      2 * (FDF N G).card ≤ fdfExactBound2 N := by
  have hs := fdf_add_complement_card N G
  have hb := fdfExactBound_add_turan34ExactLowerBound N
  have he := two_mul_fdfExactBound N
  omega

open scoped Classical in
theorem complement_exact_iff (N : ℕ) (G : Fin N → Fin N → Prop) :
    (complement N G).card = turan34ExactLowerBound N ↔
      2 * (FDF N G).card = fdfExactBound2 N := by
  have hs := fdf_add_complement_card N G
  have hb := fdfExactBound_add_turan34ExactLowerBound N
  have he := two_mul_fdfExactBound N
  omega

open scoped Classical in
theorem balanced_complement_card (N : ℕ) :
    (complement N (balanced N)).card = turan34ExactLowerBound N :=
  (complement_exact_iff N (balanced N)).mpr (balanced_card N)

open scoped Classical in
theorem six_mul_choose_three (N : ℕ) :
    6 * N.choose 3 = N * (N - 1) * (N - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 3
  norm_num [Nat.descFactorial, Nat.factorial] at h
  nlinarith only [h]

open scoped Classical in
theorem six_mul_choose_three_int (N : ℕ) :
    6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  have h := six_mul_choose_three N
  by_cases hN : 2 ≤ N
  · have hN1 : 1 ≤ N := by omega
    have hz := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast [Nat.cast_sub hN1, Nat.cast_sub hN] at hz
    exact hz
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    all_goals norm_num [Nat.choose]

open scoped Classical in
theorem cast_two_mul_fdfExactBound (N : ℕ) :
    2 * (fdfExactBound N : ℤ) = (fdfExactBound2 N : ℤ) := by
  exact_mod_cast two_mul_fdfExactBound N

open scoped Classical in
theorem cast_bound_split (N : ℕ) :
    (fdfExactBound N : ℤ) + turan34ExactLowerBound N = (N.choose 3 : ℤ) := by
  exact_mod_cast fdfExactBound_add_turan34ExactLowerBound N

open scoped Classical in
theorem cast_turan34ExactLowerBound_mul3 (n : ℕ) :
    (turan34ExactLowerBound (3 * n) : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  have hc := six_mul_choose_three_int (3 * n)
  have hf := cast_two_mul_fdfExactBound (3 * n)
  rw [cast_fdfExactBound2_mul3] at hf
  have hs := cast_bound_split (3 * n)
  push_cast at hc
  nlinarith only [hc, hf, hs]

open scoped Classical in
theorem cast_turan34ExactLowerBound_mul3_add1 (n : ℕ) :
    (turan34ExactLowerBound (3 * n + 1) : ℤ) =
      (n : ℤ) ^ 2 * (2 * (n : ℤ) - 1) := by
  have hc := six_mul_choose_three_int (3 * n + 1)
  have hf := cast_two_mul_fdfExactBound (3 * n + 1)
  rw [cast_fdfExactBound2_mul3_add1] at hf
  have hs := cast_bound_split (3 * n + 1)
  push_cast at hc
  nlinarith only [hc, hf, hs]

open scoped Classical in
theorem cast_turan34ExactLowerBound_mul3_add2 (n : ℕ) :
    (turan34ExactLowerBound (3 * n + 2) : ℤ) =
      (n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) := by
  have hc := six_mul_choose_three_int (3 * n + 2)
  have hf := cast_two_mul_fdfExactBound (3 * n + 2)
  rw [cast_fdfExactBound2_mul3_add2] at hf
  have hs := cast_bound_split (3 * n + 2)
  push_cast at hc
  nlinarith only [hc, hf, hs]

@[simp] theorem turan34ExactLowerBound_mul3 (n : ℕ) :
    turan34ExactLowerBound (3 * n) = n * (n - 1) * (2 * n - 1) := by
  have h := cast_turan34ExactLowerBound_mul3 n
  by_cases hz : n = 0
  · subst n
    norm_num at h ⊢
    exact_mod_cast h
  · have hn : 1 ≤ n := by omega
    have hn2 : 1 ≤ 2 * n := by omega
    have hc : ((n * (n - 1) * (2 * n - 1) : ℕ) : ℤ) =
        (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
      push_cast [Nat.cast_sub hn, Nat.cast_sub hn2]
      rfl
    rw [← hc] at h
    exact_mod_cast h

@[simp] theorem turan34ExactLowerBound_mul3_add1 (n : ℕ) :
    turan34ExactLowerBound (3 * n + 1) = n ^ 2 * (2 * n - 1) := by
  have h := cast_turan34ExactLowerBound_mul3_add1 n
  by_cases hz : n = 0
  · subst n
    norm_num at h ⊢
    exact_mod_cast h
  · have hn : 1 ≤ 2 * n := by omega
    have hc : ((n ^ 2 * (2 * n - 1) : ℕ) : ℤ) =
        (n : ℤ) ^ 2 * (2 * (n : ℤ) - 1) := by
      push_cast [Nat.cast_sub hn]
      rfl
    rw [← hc] at h
    exact_mod_cast h

@[simp] theorem turan34ExactLowerBound_mul3_add2 (n : ℕ) :
    turan34ExactLowerBound (3 * n + 2) = n ^ 2 * (2 * n + 1) := by
  have h := cast_turan34ExactLowerBound_mul3_add2 n
  exact_mod_cast h

end FonDerFlaassV2
