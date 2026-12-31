/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Counting

/-! A scale good simultaneously for every growth estimate used in
the spectral argument. The square costs k, the 58th power only k⁶. -/

@[expose] public noncomputable section
namespace BGT.Balls
open Real Finset
open scoped Pointwise

theorem log_two_upper : log 2 ≤ 0.694 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem large_log {d : ℝ} (hd : 1 / 2 < d) : 1000000 ≤ exp (252 * d) := by
  have e := pow_le_pow_left₀ (by linarith) (add_one_le_exp (252 * d / 4)) 4
  rw [← exp_natCast_mul, show (↑(4 : ℕ) : ℝ) * (252 * d / 4) = 252 * d by push_cast; ring] at e
  exact le_trans (by norm_num : (1000000 : ℝ) ≤ 32 ^ 4)
    ((pow_le_pow_left₀ (by norm_num) (by linarith) _).trans e)

theorem slow_parameter {d : ℝ} (hd : 0.999 < d) :
    2 ≤ ⌈exp (0.7 * d)⌉₊ ∧ (⌈exp (0.7 * d)⌉₊:ℝ) ≤ exp (0.7 * d + 0.405) := by
  have a : 2 ≤ exp (0.7 * d) :=
    (log_le_iff_le_exp (by norm_num)).mp (by linarith [log_two_upper])
  have b : 2.01 ≤ exp (0.7 * d) := by
    refine le_trans ?_ (exp_le_exp.mpr (by linarith : 0.699 ≤ 0.7 * d))
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have c : 1.498 ≤ exp 0.405 := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ⟨by exact_mod_cast a.trans (Nat.le_ceil _),?_⟩
  rw [exp_add]
  linarith only [b, Nat.ceil_lt_add_one (exp_pos (0.7 * d)).le,
    mul_le_mul_of_nonneg_left c (exp_pos (0.7 * d)).le]

theorem profile_cost {k : ℕ} {d L : ℝ} (budget : exp (56 * d + 195.6) ≤ L)
    (le : (k : ℝ) ≤ exp (0.7 * d + 0.405)) :
    (2 : ℝ) ^ (512 * Local.Paths.bits k 1 ^ 2) < exp (L / 256) := by
  have b : ((k ^ 80 : ℕ) : ℝ) ≤ exp (56 * d + 32.4) := by
    have exponent : 56 * d + 32.4 = (↑(80 : ℕ) : ℝ) * (0.7 * d + 0.405) := by
      push_cast
      ring
    rw [Nat.cast_pow, exponent, exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) le _
  have s : (2 : ℝ) ^ 235 < exp 163.2 := by
    apply (log_lt_iff_lt_exp (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith [log_two_upper]
  have cost : 256 * (512 * Local.Paths.bits k 1 ^ 2) ≤ 2 ^ 235 * k ^ 80 := by
    unfold Local.Paths.bits
    ring_nf
    omega
  have t : 256 * ((512 * Local.Paths.bits k 1 ^ 2 : ℕ) : ℝ) < L := by
    refine lt_of_lt_of_le ?_ budget
    rw [show 56 * d + 195.6 = 163.2 + (56 * d + 32.4) by ring, exp_add]
    apply lt_of_le_of_lt (by exact_mod_cast cost :
      256 * ((512 * Local.Paths.bits k 1 ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 235 * (↑(k ^ 80 : ℕ) : ℝ))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity))
      (mul_lt_mul_of_pos_right s (exp_pos _))
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_two_upper])).trans_lt
    ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 256)).mpr t)

theorem slow_multiplier {d : ℝ} (hd : 0 < d) {k : ℕ} (le : exp (0.7 * d) ≤ k)
    (i : ℕ) :
    exp (log (↑(i + 1 : ℕ) : ℝ) * (1.008 * d)) ≤ Local.multiplier k 1 i := by
  have aux (n : ℕ) (b : i + 1 ≤ 2 ^ n) :
      exp (log (↑(i + 1 : ℕ) : ℝ) * (1.008 * d)) ≤ ((k ^ n : ℕ) : ℝ) := by
    have q := log_le_log (by positivity : 0 < (↑(i + 1 : ℕ) : ℝ))
      (by exact_mod_cast b : (↑(i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n)
    rw [log_pow] at q
    rw [Nat.cast_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le le n)
    rw [← exp_natCast_mul, exp_le_exp]
    have a := q.trans (mul_le_mul_of_nonneg_left log_two_upper (Nat.cast_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right a hd.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le]
  unfold Local.multiplier
  split
  · simpa only [pow_zero] using aux 0 (by omega)
  split
  · simpa only [pow_one] using aux 1 (by omega)
  simp only [one_pow, mul_one]
  split
  · exact aux 3 (by omega)
  split
  · exact aux 5 (by omega)
  split
  · exact aux 6 (by omega)
  exact aux i Nat.lt_two_pow_self

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
variable (one : (1 : G) ∈ S)
include one

theorem select_scale {R : ℕ} {d : ℝ} (hd : 0 < d) (r : 1 < (R : ℝ))
    (large : 1000000 ≤ log R) (bound : ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ d * S.card) :
    ∃ t : ℕ, exp (log R / 256) ≤ (t : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 200 →
        ((S ^ (t * j)).card : ℝ) ≤ exp (log j * (1.008 * d)) * (S ^ t).card := by
  let L := log R
  let n := ⌈exp (L / 256)⌉₊
  let f (i : ℕ) := exp (log i * (1.008 * d))
  let a (i : ℕ) := ((S ^ i).card : ℝ)
  have rp : 0 < (R : ℝ) := zero_lt_one.trans r
  have lp : 0 < L := log_pos r
  have np : 1 ≤ n := Nat.ceil_pos.mpr (exp_pos _)
  have nu : log n ≤ 1 + L / 256 := by
    apply (log_le_iff_le_exp (by exact_mod_cast np : 0 < (n : ℝ))).mpr
    rw [exp_add]
    have h := Nat.ceil_lt_add_one (exp_pos (L / 256)).le
    change (n : ℝ) < _ at h
    have u : 1 ≤ exp (L / 256) := by linarith [add_one_le_exp (L / 256)]
    exact le_trans (by linarith : (n : ℝ) ≤ 2 * exp (L / 256))
      (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le)
  change 1000000 ≤ L at large
  have nr : n ≤ R := by
    apply Nat.ceil_le.mpr
    exact (exp_le_exp.mpr (by linarith : L / 256 ≤ L)).trans_eq (exp_log rp)
  obtain ⟨t, tm, maximal⟩ := exists_max_image (Icc n R) (fun i => a i / f i)
    ⟨n, mem_Icc.mpr ⟨le_rfl, nr⟩⟩
  obtain ⟨nt, tr⟩ := mem_Icc.mp tm
  have tp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have p : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, one⟩)
  have fn : 0 < f n := exp_pos _
  have ft : 0 < f t := exp_pos _
  have b := (div_le_div_iff₀ fn ft).mp (maximal n (mem_Icc.mpr ⟨le_rfl, nr⟩))
  have bn : (S.card : ℝ) ≤ a n := Nat.cast_le.mpr (card_le_card (by
    simpa using pow_subset_pow_right one np))
  have bt : a t ≤ exp (L * d) * S.card := by
    rw [rpow_def_of_pos rp] at bound
    exact (Nat.cast_le.mpr (card_le_card (pow_subset_pow_right one tr))).trans bound
  have lim : f t ≤ exp (L * d) * f n := by
    apply le_of_mul_le_mul_left _ p
    exact ((mul_le_mul_of_nonneg_right bn ft.le).trans b).trans
      ((mul_le_mul_of_nonneg_right bt fn.le).trans_eq (by ring))
  unfold f at lim
  rw [← exp_add, exp_le_exp] at lim
  have tlog : log t + 200 ≤ L := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [lim, mul_le_mul_of_nonneg_right nu hd.le,
      mul_le_mul_of_nonneg_right large hd.le, hd]
  refine ⟨t, (Nat.le_ceil _).trans (Nat.cast_le.mpr nt),?_⟩
  intro j hj up
  have jp : 0 < (j : ℝ) := by exact_mod_cast hj
  have room : t * j ≤ R := by
    have l : log ((t : ℝ) * j) ≤ L := by
      rw [log_mul tp.ne' jp.ne']
      apply (add_le_add_right _ _).trans tlog
      exact (log_le_sub_one_of_pos jp).trans ((sub_le_self _ zero_le_one).trans (by exact_mod_cast
          up))
    have u := ((log_le_iff_le_exp (by positivity)).mp l).trans_eq (exp_log rp)
    exact_mod_cast u
  have m := maximal (t * j) (mem_Icc.mpr ⟨nt.trans (Nat.le_mul_of_pos_right _ hj), room⟩)
  have z := (div_le_div_iff₀ (exp_pos _) ft).mp m
  have e : f (t * j) = exp (log j * (1.008 * d)) * f t := by
    unfold f
    rw [Nat.cast_mul, log_mul tp.ne' jp.ne', add_mul, exp_add, mul_comm]
  change a (t * j) * f t ≤ a t * f (t * j) at z
  rw [e] at z
  exact le_of_mul_le_mul_right (z.trans_eq (by unfold a; ring)) ft

end BGT.Balls
