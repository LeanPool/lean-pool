/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

/-! # Growth scale in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Balls
open Real
open scoped Pointwise


theorem log_five : log 5 ≤ 1.6095 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 12)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- A fifth-power cover of the square needs no symmetrization of its centres. -/
theorem parameter {d : ℝ} (hd : 1 / 2 < d) :
    2 ≤ ⌊exp (1.616 * d)⌋₊ ∧ (⌊exp (1.616 * d)⌋₊:ℝ) ≤ exp (1.616 * d) := by
  refine ⟨Nat.le_floor ?_, Nat.floor_le (exp_pos _).le⟩
  apply le_trans _ (exp_le_exp.mpr (by linarith : 0.8 ≤ 1.616 * d))
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 3)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Bound the coset count without evaluating the large natural powers. -/
theorem few_cosets {k : ℕ} {d L : ℝ} (hd : 1 / 2 < d) (eq : exp (866 * d) = L)
    (le : (k : ℝ) ≤ exp (1.616 * d)) :
    (2 : ℝ) ^ (k ^ explicitCoverExponent) < exp (L / 256) := by
  have b : ((k ^ explicitCoverExponent : ℕ) : ℝ) ≤ exp (854.864 * d) := by
    have exponent : 854.864 * d = (↑explicitCoverExponent : ℝ) * (1.616 * d) := by
      unfold explicitCoverExponent explicitPackingExponent
      norm_num
      ring
    rw [Nat.cast_pow, exponent, exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) le _
  have s : 256 < exp (11.136 * d) := by
    apply lt_of_lt_of_le _ (exp_le_exp.mpr (by linarith : 5.56 ≤ 11.136 * d))
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 16)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have t : 256 * ((k ^ explicitCoverExponent : ℕ) : ℝ) < L := by
    rw [← eq, show 866 * d = 11.136 * d + 854.864 * d by ring, exp_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_lt_mul_of_pos_right s (exp_pos _))
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_pow]
  have two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (Nat.cast_nonneg _) two)
  exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 256)).mpr t

/-- Starting at the rounded 256th root, the steps by five fit below R
and suffice for the pigeonhole argument. -/
theorem scales {R : ℕ} (big : 16 ≤ R) {d : ℝ} (hd : 1 / 2 < d)
    (eq : 866 * d = log (log R)) :
    ∃ n q : ℕ, 1 ≤ n ∧ 0 < q ∧ 5 ^ q * n ≤ R ∧
      (R : ℝ) ^ d ≤ exp (1.616 * d) ^ q ∧
      (2 : ℕ) ^ (⌊exp (1.616 * d)⌋₊ ^ explicitCoverExponent) < n := by
  let L := log R
  let n := ⌈exp (L / 256)⌉₊
  let q := ⌈L / 1.616⌉₊
  have r : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have rp : 0 < (R : ℝ) := zero_lt_one.trans r
  have lp : 0 < L := log_pos r
  have hl : exp (866 * d) = L := by rw [eq]; exact exp_log lp
  have large : 1000000 ≤ L := by
    have e := pow_le_pow_left₀ (by linarith) (add_one_le_exp (866 * d / 3)) 3
    have exponent : (↑(3 : ℕ) : ℝ) * (866 * d / 3) = 866 * d := by
      push_cast
      ring
    rw [← exp_natCast_mul, exponent, hl] at e
    exact le_trans (by norm_num : (1000000 : ℝ) ≤ 100 ^ 3)
      ((pow_le_pow_left₀ (by norm_num) (by linarith) _).trans e)
  have nl : exp (L / 256) ≤ (n : ℝ) := Nat.le_ceil _
  have qu : (q : ℝ) < L / 1.616 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ql : L / 1.616 ≤ (q : ℝ) := Nat.le_ceil _
  have ql := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.616)).mp ql
  have qu := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.616)).mp (sub_lt_iff_lt_add.mpr qu)
  have u : 1 ≤ exp (L / 256) := by linarith [add_one_le_exp (L / 256)]
  have np : 1 ≤ n := by exact_mod_cast u.trans nl
  have qp : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q : ℝ))
  refine ⟨n, q, np, qp,?_,?_,?_⟩
  · have a : (n : ℝ) ≤ exp (1 + L / 256) := by
      rw [exp_add]
      have h := Nat.ceil_lt_add_one (exp_pos (L / 256)).le
      change (n : ℝ) < _ at h
      exact le_trans (by linarith : (n : ℝ) ≤ 2 * exp (L / 256))
        (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le)
    have b : (5 : ℝ) ^ q ≤ exp ((q : ℝ) * 1.6095) := by
      rw [exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp log_five) _
    have c := mul_le_mul b a (Nat.cast_nonneg _) (exp_pos _).le
    rw [← exp_add] at c
    have e : (5 : ℝ) ^ q * n ≤ R := c.trans
      ((exp_le_exp.mpr (by linarith : (q : ℝ) * 1.6095 + (1 + L / 256) ≤ L)).trans_eq (exp_log rp))
    exact_mod_cast e
  · rw [rpow_def_of_pos rp, ← exp_natCast_mul]
    apply exp_le_exp.mpr
    change L * d ≤ _
    linarith only [mul_le_mul_of_nonneg_right ql (by linarith : 0 ≤ d)]
  · have b := (few_cosets hd hl (parameter hd).2).trans_le nl
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact b

theorem pigeonhole {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    (one : (1 : G) ∈ S) {K : ℝ} (pos : 0 ≤ K) {n q R : ℕ} (np : 1 ≤ n) (qp : 0 < q)
    (room : 5 ^ q * n ≤ R) (bound : ((S ^ R).card : ℝ) ≤ K ^ q * S.card) :
    ∃ t ≥ n, ((S ^ (5 * t)).card : ℝ) ≤ K * (S ^ t).card := by
  by_contra! h
  have step (i : ℕ) :
      K * (S ^ (5 ^ i * n)).card < ((S ^ (5 ^ (i + 1) * n)).card : ℝ) := by
    rw [pow_succ' 5 i, mul_assoc]
    exact h _ (Nat.le_mul_of_pos_left _ (by positivity))
  have lower (i : ℕ) : K ^ i * S.card ≤ ((S ^ (5 ^ i * n)).card : ℝ) := by
    induction i with
    | zero =>
      simp only [pow_zero, one_mul]
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      simpa using Finset.pow_subset_pow_right one np
    | succ i ih =>
      rw [pow_succ' K i, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih pos).trans (step i).le
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero qp.ne'
  have high := (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.pow_subset_pow_right one room))).trans bound
  rw [pow_succ' K i, mul_assoc] at high
  exact not_lt_of_ge (high.trans (mul_le_mul_of_nonneg_left (lower i) pos)) (step i)

end BGT.Balls
