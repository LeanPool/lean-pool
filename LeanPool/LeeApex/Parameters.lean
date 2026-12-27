/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.Positivity

/-! Choosing the field size and the number of colours in the palette. -/

@[expose] public section

namespace Apex

private theorem cube_root (n : ℕ) : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
  simpa only [Nat.cast_ofNat, one_div] using
    Real.rpow_inv_natCast_pow (by positivity : (0 : ℝ) ≤ n) (by decide : (3 : ℕ) ≠ 0)

theorem prime_scale {n : ℕ} (hn : 3376 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ 27 * n ≤ q ^ 3 ∧ (q : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let x := (n : ℝ) ^ (1 / 3 : ℝ)
  have hx : 1 ≤ x :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hx' : 0 < 3 * x := by linarith
  let k := ⌈3 * x⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hx'
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul k hk.ne'
  refine ⟨q, hq, ?_, ?_⟩
  · have h : 3 * x ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo.le)
    have hc := pow_le_pow_left₀ hx'.le h 3
    rw [mul_pow, show x ^ 3 = (n : ℝ) from cube_root n] at hc
    norm_num at hc
    exact_mod_cast hc
  · have h : (q : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hhi
    have hceil : (k : ℝ) < 3 * x + 1 := Nat.ceil_lt_add_one hx'.le
    change (q : ℝ) ≤ 8 * x
    linarith only [h, hceil, hx]

theorem palette_scale {t q : ℕ} (ht : 3376 ≤ t) (hq : t ≤ q ^ 3) :
    ∃ h : ℕ, 0 < h ∧ h ≤ q ∧ 3375 * h ^ 3 < t ∧ (t : ℝ) ^ (1 / 3 : ℝ) ≤ 30 * (h : ℝ) := by
  have hq1 : 1 ≤ q := by
    by_contra! hh
    have he : q = 0 := by omega
    rw [he, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hq
    omega
  let h := Nat.findGreatest (fun j => 3375 * j ^ 3 < t) q
  have h₁ : 3375 * (1 : ℕ) ^ 3 < t := by norm_num; omega
  have hpos : 1 ≤ h := Nat.le_findGreatest (P := fun j => 3375 * j ^ 3 < t) hq1 h₁
  have hle : h ≤ q := Nat.findGreatest_le q
  have hlt : 3375 * h ^ 3 < t :=
    Nat.findGreatest_spec (P := fun j => 3375 * j ^ 3 < t) hq1 h₁
  have hnext : h + 1 ≤ q := by
    by_contra! hn
    have he : h = q := by omega
    rw [he] at hlt
    omega
  have ht' : t ≤ 3375 * (h + 1) ^ 3 := le_of_not_gt
    (Nat.findGreatest_is_greatest (P := fun j => 3375 * j ^ 3 < t) (Nat.lt_succ_self h) hnext)
  refine ⟨h, hpos, hle, hlt, le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) ?_⟩
  rw [cube_root]
  have ha : t ≤ (30 * h) ^ 3 := calc
    _ ≤ 3375 * (h + 1) ^ 3 := ht'
    _ = (15 * (h + 1)) ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
  exact_mod_cast ha

end Apex
