/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyFew

/-! A general conversion of a quasipolynomial covering index to a
one-scale growth threshold. D can be any integer at least two. -/

@[expose] public noncomputable section
namespace BGT.Root
open Real

variable {b D u R : ℕ} {d : ℝ}

theorem growth_parameter (bp : 4 ≤ b) (dp : 2 ≤ D) (big : 16 ≤ R) (high : 1 / 2 < d)
    (bound : d * (16 * b) ≤ (log R) ^ ((1 : ℝ) / D)) :
    ∃ u : ℕ, b ≤ u ∧ 8 * d ≤ u ∧ 16 * (u : ℝ) ^ D ≤ log R := by
  let v := (log R) ^ ((1 : ℝ) / D)
  let u := ⌊v / 4⌋₊
  have large : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have dn : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have power : v ^ D = log R := by
    unfold v
    rw [← Real.rpow_mul_natCast (log_pos large).le, one_div, inv_mul_cancel₀ dn, Real.rpow_one]
  change d * (16 * b) ≤ v at bound
  have br : 4 ≤ (b : ℝ) := by exact_mod_cast bp
  have bv : 8 * (b : ℝ) ≤ v := by nlinarith
  have dv : 64 * d ≤ v := by nlinarith
  have vu : v / 4 < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have uv : 4 * (u : ℝ) ≤ v := by
    have e : (u : ℝ) ≤ v / 4 := Nat.floor_le (by linarith)
    linarith
  refine ⟨u, Nat.le_floor (by linarith), by linarith,?_⟩
  have p := pow_le_pow_left₀ (by positivity) uv D
  rw [mul_pow, power] at p
  apply le_trans _ p
  exact mul_le_mul_of_nonneg_right ((by norm_num : (16 : ℝ) ≤ 4 ^ 2).trans
    (pow_le_pow_right₀ (by norm_num) dp)) (by positivity)

theorem clean_scales (big : 16 ≤ R) (dp : 2 ≤ D) (up : 4 ≤ u) (price : 8 * d ≤ u)
    (cap : 16 * (u : ℝ) ^ D ≤ log R) :
    ∃ n q : ℕ, 1 ≤ n ∧ 0 < q ∧ 5 ^ q * n ≤ R ∧
      (R : ℝ) ^ d ≤ ((↑(2 ^ u : ℕ) : ℝ)) ^ q ∧ (2 : ℕ) ^ (u ^ D) < n := by
  let L := log R
  let n := ⌈exp (L / 4)⌉₊
  let q := ⌈L / 4⌉₊
  have rp : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have rp' := zero_lt_one.trans rp
  have lp : 0 < L := log_pos rp
  have ur : 4 ≤ (u : ℝ) := by exact_mod_cast up
  have large : 64 ≤ L := by
    have t : (4 : ℝ) ≤ (u : ℝ) ^ D :=
      ur.trans (le_self_pow₀ (by linarith) (by omega : D ≠ 0))
    unfold L
    linarith
  have low : 1 / 2 ≤ log 2 := by
    have a := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ)<2)
    norm_num at a
    linarith
  have hi : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have nl : exp (L / 4) ≤ (n : ℝ) := Nat.le_ceil _
  have nu : (n : ℝ) < exp (L / 4) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have qu : (q : ℝ) < L / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ql : L / 4 ≤ (q : ℝ) := Nat.le_ceil _
  have p : 1 ≤ exp (L / 4) := by linarith [add_one_le_exp (L / 4)]
  have np : 1 ≤ n := by exact_mod_cast p.trans nl
  have qp : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q : ℝ))
  refine ⟨n, q, np, qp,?_,?_,?_⟩
  · have a : (n : ℝ) ≤ exp (1 + L / 4) := by
      rw [exp_add]
      exact le_trans (by linarith : (n : ℝ) ≤ 2 * exp (L / 4))
        (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le)
    have b : (5 : ℝ) ^ q ≤ exp ((q : ℝ) * 2) := by
      rw [exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num)
        ((log_le_iff_le_exp (by norm_num)).mp (Balls.log_five.trans (by norm_num))) _
    have c := mul_le_mul b a (Nat.cast_nonneg _) (exp_pos _).le
    rw [← exp_add] at c
    have e : (5 : ℝ) ^ q * n ≤ R := c.trans
      ((exp_le_exp.mpr (by linarith : (q : ℝ) * 2 + (1 + L / 4) ≤ L)).trans_eq (exp_log rp'))
    exact_mod_cast e
  · rw [← log_le_log_iff (Real.rpow_pos_of_pos rp' _) (by positivity),
      log_rpow rp', log_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    calc
      _ ≤ ((u : ℝ) / 8) * L := mul_le_mul_of_nonneg_right (by linarith) lp.le
      _ = L / 4 * ((u : ℝ) * (1 / 2)) := by ring
      _ ≤ _ := mul_le_mul ql (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
        (by positivity) (Nat.cast_nonneg _)
  apply (Nat.cast_lt (α := ℝ)).mp
  apply lt_of_lt_of_le _ nl
  rw [← log_lt_iff_lt_exp (by positivity), Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hi)
  change 16 * (u : ℝ) ^ D ≤ L at cap
  linarith

end BGT.Root
