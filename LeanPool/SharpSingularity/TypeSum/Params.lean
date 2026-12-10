/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The moduli in degree three

`p ∈ (n^{0.49}, 2 n^{0.49} + 2]` and `r ∈ (B√n/p, 2B√n/p + 4]` are Bertrand primes, so that
`B √n < q = p r ≤ 12 B √n`, `r < p`, and both exceed `3` for large `n`.
-/

@[expose] public section

namespace SharpSingularity

open Filter Topology

/-- A Bertrand prime in `(m, 2m]`. -/
noncomputable def bertrandPrime (m : ℕ) : ℕ :=
  if h : m = 0 then 2 else Classical.choose (Nat.exists_prime_lt_and_le_two_mul m h)

theorem bertrandPrime_spec {m : ℕ} (hm : m ≠ 0) :
    (bertrandPrime m).Prime ∧ m < bertrandPrime m ∧ bertrandPrime m ≤ 2 * m := by
  unfold bertrandPrime
  rw [dite_eq_right_of_eq_false (eq_false hm)]
  exact Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul m hm)

/-- The predecessor prime in degree three. -/
noncomputable def pThree (n : ℕ) : ℕ := bertrandPrime (⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1)

/-- The second prime in degree three. -/
noncomputable def rThree (B : ℝ) (n : ℕ) : ℕ :=
  bertrandPrime (⌈B * Real.sqrt n / pThree n⌉₊ + 1)

theorem pThree_prime (n : ℕ) : (pThree n).Prime := (bertrandPrime_spec (by omega)).1

theorem rThree_prime (B : ℝ) (n : ℕ) : (rThree B n).Prime := (bertrandPrime_spec (by omega)).1

theorem pThree_gt (n : ℕ) : (n : ℝ) ^ (49 / 100 : ℝ) < pThree n := by
  have h := (bertrandPrime_spec (m := ⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1) (by omega)).2.1
  have h2 := Nat.lt_floor_add_one ((n : ℝ) ^ (49 / 100 : ℝ))
  have h3 : ((⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1 : ℕ) : ℝ) < pThree n := by
    exact_mod_cast h
  push_cast at h3
  linarith

theorem pThree_le (n : ℕ) : (pThree n : ℝ) ≤ 2 * (n : ℝ) ^ (49 / 100 : ℝ) + 2 := by
  have h := (bertrandPrime_spec (m := ⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1) (by omega)).2.2
  have h2 := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (49 / 100 : ℝ))
  have h3 : (pThree n : ℝ) ≤ ((2 * (⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h3
  linarith

theorem pThree_pos (n : ℕ) : (0 : ℝ) < pThree n := by
  exact_mod_cast (pThree_prime n).pos

theorem rThree_gt (B : ℝ) (n : ℕ) : B * Real.sqrt n / pThree n < rThree B n := by
  have h := (bertrandPrime_spec (m := ⌈B * Real.sqrt n / pThree n⌉₊ + 1) (by omega)).2.1
  have h2 := Nat.le_ceil (B * Real.sqrt n / pThree n)
  have h3 : ((⌈B * Real.sqrt n / pThree n⌉₊ + 1 : ℕ) : ℝ) < rThree B n := by exact_mod_cast h
  push_cast at h3
  linarith

theorem rThree_le {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (rThree B n : ℝ) ≤ 2 * (B * Real.sqrt n / pThree n) + 4 := by
  have h := (bertrandPrime_spec (m := ⌈B * Real.sqrt n / pThree n⌉₊ + 1) (by omega)).2.2
  have h0 : 0 ≤ B * Real.sqrt n / pThree n := by
    have := pThree_pos n; positivity
  have h2 := Nat.ceil_lt_add_one h0
  have h3 : (rThree B n : ℝ) ≤ ((2 * (⌈B * Real.sqrt n / pThree n⌉₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h3
  linarith

/-- `B √n < p r`. -/
theorem lt_pThree_mul_rThree (B : ℝ) (n : ℕ) :
    B * Real.sqrt n < ((pThree n * rThree B n : ℕ) : ℝ) := by
  have hp := pThree_pos n
  have h := rThree_gt B n
  rw [div_lt_iff₀ hp] at h
  push_cast
  linarith

theorem rpow_49_le_sqrt (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ (49 / 100 : ℝ) ≤ Real.sqrt n := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

/-- `p r ≤ 20 B √n`. -/
theorem pThree_mul_rThree_le {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    ((pThree n * rThree B n : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n := by
  have hp := pThree_pos n
  have hr := rThree_le (by linarith : (0 : ℝ) ≤ B) n
  have hpl := pThree_le n
  have h49 := rpow_49_le_sqrt n hn
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  push_cast
  calc (pThree n : ℝ) * rThree B n ≤ pThree n * (2 * (B * Real.sqrt n / pThree n) + 4) :=
        mul_le_mul_of_nonneg_left hr hp.le
    _ = 2 * B * Real.sqrt n + 4 * pThree n := by field_simp
    _ ≤ 20 * B * Real.sqrt n := by
        have : Real.sqrt n ≤ B * Real.sqrt n := by nlinarith
        linarith

theorem eventually_rpow_gt {y : ℝ} (hy : 0 < y) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c < (n : ℝ) ^ y :=
  ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop c

/-- For large `n`: `3 < r < p`. -/
theorem eventually_three_lt_rThree_lt_pThree {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, 3 < rThree B n ∧ rThree B n < pThree n := by
  filter_upwards [eventually_rpow_gt (y := 1 / 100) (by norm_num) 12,
    eventually_rpow_gt (y := 48 / 100) (by norm_num) (2 * B + 4),
    eventually_ge_atTop 1] with n h1 h48 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pThree_pos n
  have hpg := pThree_gt n
  have hpl := pThree_le n
  have h49 : (1 : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  have hsq : Real.sqrt n = (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) := by
    rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
  have h01 : 0 < (n : ℝ) ^ (1 / 100 : ℝ) := by positivity
  have h49' : (n : ℝ) ^ (49 / 100 : ℝ) = (n : ℝ) ^ (48 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  constructor
  · -- `r > B √n / p ≥ √n / (4 n^{.49}) = n^{.01}/4 > 3`
    have hr := rThree_gt B n
    have : (3 : ℝ) < B * Real.sqrt n / pThree n := by
      rw [lt_div_iff₀ hp, hsq]
      have : (pThree n : ℝ) ≤ 4 * (n : ℝ) ^ (49 / 100 : ℝ) := by linarith
      have hX := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (n : ℝ) ^ (49 / 100 : ℝ))
      have hX0 : 0 ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) := by positivity
      have : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) ≤
          B * ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ)) := by nlinarith
      linarith
    exact_mod_cast this.trans hr
  · -- `r ≤ 2B√n/p + 4 < 2B n^{.01} + 4 ≤ (2B+4) n^{.01} < n^{.49} < p`
    have hr := rThree_le (by linarith : (0 : ℝ) ≤ B) n
    have hdiv : B * Real.sqrt n / pThree n ≤ B * (n : ℝ) ^ (1 / 100 : ℝ) := by
      rw [div_le_iff₀ hp, hsq]
      have : 0 ≤ B * (n : ℝ) ^ (1 / 100 : ℝ) := by positivity
      nlinarith
    have h1' : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hn' (by norm_num)
    have : (rThree B n : ℝ) < pThree n := by
      have : (2 * B + 4) * (n : ℝ) ^ (1 / 100 : ℝ) < (n : ℝ) ^ (49 / 100 : ℝ) := by
        rw [h49']; exact mul_lt_mul_of_pos_right h48 h01
      nlinarith
    exact_mod_cast this

end SharpSingularity
