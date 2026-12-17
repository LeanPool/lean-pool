/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jet

/-! # A uniform bound for the degree-three price on a full strip -/

public section
namespace LiebAll.Rank
open Polynomial Finset

private theorem coeff_bound (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (hb : ∀ x ∈ S, f x ≤ B) :
    let P := ∏ x ∈ S, lin (f x)
    let M := (S.card : ℚ)*B
    P.coeff 0 = 1 ∧
    P.coeff 1 ∈ Set.Icc 0 M ∧ P.coeff 2 ∈ Set.Icc 0 (M^2) ∧ P.coeff 3 ∈ Set.Icc 0 (M^3) := by
  induction S using Finset.induction_on with
  | empty => norm_num [coeff_one]
  | insert x S hx ih =>
    obtain ⟨h0, ⟨hp1,hu1⟩, ⟨hp2,hu2⟩, ⟨hp3,hu3⟩⟩ :=
      ih (fun y hy => hb y (mem_insert_of_mem hy))
    have hx' : (f x : ℚ) ≤ B := by exact_mod_cast hb x (mem_insert_self _ _)
    simp only [prod_insert hx, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
      Set.mem_Icc, lin, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul,
      coeff_X_mul_zero, coeff_X_mul]
    simp only [lin] at h0 hp1 hu1 hp2 hu2 hp3 hu3
    rw [h0]
    let M : ℚ := (S.card : ℚ)*B
    have hM : 0 ≤ M := by unfold M; positivity
    have hb' : (0:ℚ) ≤ B := Nat.cast_nonneg _
    refine ⟨by ring, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · linarith only [hu1,hx']
    · have h := mul_le_mul hx' hu1 hp1 hb'
      unfold M at hM
      nlinarith only [hu2,h,mul_nonneg hM hb',sq_nonneg (B : ℚ)]
    · have h := mul_le_mul hx' hu2 hp2 hb'
      have h' : 0 ≤ (B : ℚ)*M^2 := by positivity
      have h'' : 0 ≤ (B : ℚ)^2*M := by positivity
      have h''' : 0 ≤ (B : ℚ)^3 := by positivity
      unfold M at h' h''
      linarith only [hu3,h,h',h'',h''']

theorem third_le {q : ℕ} (hq : 3 ≤ q) {S : Finset ℕ} (hS : S.card = q)
    (hb : ∀ x ∈ S, x ≤ 2 * q - 2) :
    third q (poly q S) ≤ 32*(q : ℚ)^6 := by
  have hs := coeff_bound S (fun x => q+x) (3*q) (fun x hx => by have := hb x hx; omega)
  rw [hS] at hs
  have hb' := coeff_bound (range q) id q (fun x hx => (mem_range.mp hx).le)
  rw [card_range] at hb'
  dsimp only [id_eq, Set.mem_Icc] at hs hb'
  push_cast at hs
  obtain ⟨-, ⟨p1,h1⟩, ⟨p2,h2⟩, ⟨-,h3⟩⟩ := hs
  obtain ⟨-, ⟨b1,k1⟩, ⟨b2,k2⟩, ⟨b3,-⟩⟩ := hb'
  have hf : 0 ≤ first q (poly q S) := by
    rw [first, sub_nonneg]
    have hsum (T : Finset ℕ) (f : ℕ → ℕ) :
        (∏ x ∈ T, lin (f x)).coeff 1 = ∑ x ∈ T, (f x : ℚ) := by
      induction T using Finset.induction_on with
      | empty => norm_num [coeff_one]
      | insert x T hx ih =>
        have h0 : (∏ y ∈ T, lin (f y)).coeff 0 = 1 := by
          rw [coeff_zero_eq_eval_zero]; simp [lin, eval_prod]
        rw [prod_insert hx, sum_insert hx, lin, add_mul, one_mul, mul_assoc, coeff_add,
          coeff_C_mul, coeff_X_mul, h0, ih, mul_one, add_comm]
    rw [base, poly, hsum, hsum]
    calc
      _ ≤ ∑ _ ∈ range q, (q : ℚ) := sum_le_sum fun j hj =>
        Nat.cast_le.mpr (mem_range.mp hj).le
      _ = ∑ _ ∈ S, (q : ℚ) := by rw [sum_const, sum_const, card_range, hS]
      _ ≤ _ := sum_le_sum fun x _ => Nat.cast_le.mpr (by omega)
  have hu : first q (poly q S) ≤ (q : ℚ)*(3*q) :=
    (sub_le_self _ b1).trans h1
  have hs' : second q (poly q S) ≤ ((q : ℚ)*(3*q))^2 :=
    ((sub_le_self _ (mul_nonneg b1 hf)).trans (sub_le_self _ b2)).trans h2
  have hl : -second q (poly q S) ≤ 4*(q : ℚ)^4 := by
    rw [second]
    have h := mul_le_mul k1 hu hf (by positivity)
    unfold poly base at *
    linarith only [h, k2, p2]
  have hu' := mul_le_mul_of_nonneg_left hl b1
  have hm := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ 4*(q : ℚ)^4)
  have hq' : (3:ℚ) ≤ q := by exact_mod_cast hq
  have he : ((q : ℚ)*(3*q))^2 ≤ (q : ℚ)^6 := by
    have h : (3:ℚ)^2 ≤ (q : ℚ)^2 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (q : ℚ)^4)]
  rw [third]
  have hx := mul_nonneg b2 hf
  unfold poly base at *
  linarith only [hx, h3, b3, hu', hm, hs', he]


theorem high_ge {q r : ℕ} {S : Finset ℕ} (hr : r ≤ q)
    (hS : S.card = q) (hb : ∀ x ∈ S, q - r ≤ x) :
    (up (2*q) q : ℚ) ≤ ∏ x ∈ S, (((r+q : ℕ) : ℚ) + x) := by
  have h (T : Finset ℕ) (ht : ∀ x ∈ T, q-r ≤ x) :
      (∏ j ∈ range T.card, (((2*q : ℕ) : ℚ) + j)) ≤ ∏ x ∈ T, (((r+q : ℕ) : ℚ) + x) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl | hne
      · simp
      let x := T.max' hne
      have hx : x ∈ T := T.max'_mem _
      have hsub : T ⊆ Icc (q-r) x := fun y hy => mem_Icc.mpr ⟨ht y hy, T.le_max' _ hy⟩
      have ht' := card_le_card hsub
      rw [Nat.card_Icc] at ht'
      rw [← card_erase_add_one hx, prod_range_succ, ← prod_erase_mul T _ hx]
      refine mul_le_mul (ih _ (erase_ssubset hx) fun y hy => ht _ (mem_erase.mp hy).2)
        ?_ (by positivity) (prod_nonneg fun _ _ => by positivity)
      have := card_erase_add_one hx
      exact_mod_cast (show 2*q + (T.erase x).card ≤ r+q+x by omega)
  have hh := h S hb
  rw [hS] at hh
  rw [up_eq]
  exact hh

end LiebAll.Rank
