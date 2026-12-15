/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From terminal word length to every sufficiently large degree

[Lemma 2.14 of Liu, Qin and Sun](https://arxiv.org/html/2611.37789v1#S2.Thmthm14) bounds both branches of the host degree
`20 * max 2 ⌈√L / 2⌉₊` and uses the successive powers of the Perron scale
to choose an iteration layer for each degree at least 343. The strict layer count
and the weak comparison of powers in the proof of Corollary 1.2 both apply at 343.
-/

@[expose] public section

namespace Hilbert16.Paper

/-- The terminal word budget gives a host degree below `24 * q ^ j`. Each integer
degree at least 343 admits a positive iteration layer, with count exceeding `(D / 343) ^ β`.

This is the arithmetic of Lemma 2.14. The ceiling branch of the natural maximum is
bounded by `10 * √L + 20`. The constant branch contributes 40, which is bounded
directly using `q ^ j > 14`. Both estimates give a degree below `24 * q ^ j`.

Successive powers of `q` select the layer. The inequality `24 * q < 343` and the
upper endpoint of the layer interval give `D / 343 < q ^ j`. Raising to the positive
exponent `β = log 367 / log q` gives the strict count comparison.
-/
theorem all_degree_arithmetic :
    let lam : ℝ := 101 + Real.sqrt 10593
    let q : ℝ := Real.sqrt lam
    let β : ℝ := Real.log 367 / Real.log q
    (∀ (j : ℕ) (L : ℝ), 1 ≤ j → 1 ≤ L → L ≤ (507 / 100 : ℝ) * lam ^ j →
      ((20 * max 2 (Nat.ceil (Real.sqrt L / 2)) : ℕ) : ℝ) < 24 * q ^ j) ∧
    24 * q < 343 ∧
    (∀ D : ℤ, 343 ≤ D → ∃ j : ℕ,
      1 ≤ j ∧ 24 * q ^ j ≤ (D : ℝ) ∧ (D : ℝ) < 24 * q ^ (j + 1)) ∧
    (∀ D : ℤ, 343 ≤ D → ∀ j : ℕ, 1 ≤ j →
      24 * q ^ j ≤ (D : ℝ) → (D : ℝ) < 24 * q ^ (j + 1) →
      ((D : ℝ) / 343) ^ β < (367 : ℝ) ^ j) := by
  dsimp only
  set lam : ℝ := 101 + Real.sqrt 10593
  set q : ℝ := Real.sqrt lam
  set β : ℝ := Real.log 367 / Real.log q
  have ht0 := Real.sqrt_nonneg (10593 : ℝ)
  have ht_sq := Real.sq_sqrt (show (0 : ℝ) ≤ 10593 by norm_num)
  have ht_lower : (100 : ℝ) < Real.sqrt 10593 := by
    exact (sq_lt_sq₀ (by norm_num) ht0).mp (by nlinarith)
  have ht_upper : Real.sqrt 10593 < (102923 / 1000 : ℝ) := by
    exact (sq_lt_sq₀ ht0 (by norm_num)).mp (by nlinarith)
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg lam
  have hq_sq : q ^ 2 = lam := Real.sq_sqrt hlam0
  have hq_lower : 14 < q := by
    apply (sq_lt_sq₀ (by norm_num) hq0).mp
    dsimp [lam] at hq_sq
    nlinarith
  have hq1 : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hcut : 24 * q < 343 := by
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num) hq0) (by norm_num)).mp
    dsimp [lam] at hq_sq
    nlinarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hβ : 0 < β := div_pos (Real.log_pos (by norm_num)) hlogq
  have hpower (j : ℕ) : (q ^ j) ^ β = (367 : ℝ) ^ j := by
    apply (Real.mul_log_eq_log_iff (pow_pos hq_pos j) (pow_pos (by norm_num) j)).mp
    rw [Real.log_pow, Real.log_pow]
    dsimp [β]
    field_simp
  refine ⟨?_, hcut, ?_, ?_⟩
  · intro j L hj hL1 hL
    have hQlower : 14 < q ^ j :=
      hq_lower.trans_le (le_self_pow₀ hq1.le (Nat.ne_of_gt hj))
    have hQpos : 0 < q ^ j := pow_pos hq_pos j
    have hlam_pow : lam ^ j = (q ^ j) ^ 2 := by
      rw [← hq_sq, ← pow_mul, ← pow_mul, Nat.mul_comm 2 j]
    rw [hlam_pow] at hL
    have hsqrt0 := Real.sqrt_nonneg L
    have hsqrt_sq := Real.sq_sqrt (show 0 ≤ L by linarith)
    have hroot : Real.sqrt L < 563 / 250 * q ^ j := by
      apply (sq_lt_sq₀ hsqrt0 (mul_nonneg (by norm_num) hQpos.le)).mp
      nlinarith [sq_pos_of_pos hQpos]
    have hlinear : 10 * Real.sqrt L + 20 < 24 * q ^ j := by linarith
    have hceil := Nat.ceil_lt_add_one (div_nonneg hsqrt0 (by norm_num : (0 : ℝ) ≤ 2))
    rcases le_total 2 (Nat.ceil (Real.sqrt L / 2)) with hc | hc
    · rw [max_eq_right hc, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · rw [max_eq_left hc]
      norm_num
      linarith
  · intro D hD
    have hDreal : (343 : ℝ) ≤ D := by exact_mod_cast hD
    obtain ⟨j, hjlo, hjhi⟩ :=
      exists_nat_pow_near (show 1 ≤ (D : ℝ) / 24 by linarith) hq1
    have hj : 1 ≤ j := by
      by_contra h
      have hj0 : j = 0 := by omega
      rw [hj0, pow_one] at hjhi
      linarith
    exact ⟨j, hj, by linarith, by linarith⟩
  · intro D hD j _hj _hjlo hjhi
    have hDreal : (343 : ℝ) ≤ D := by exact_mod_cast hD
    have hQpos : 0 < q ^ j := pow_pos hq_pos j
    have hratio : (D : ℝ) / 343 < q ^ j := by
      rw [pow_succ] at hjhi
      nlinarith [mul_pos (sub_pos.mpr hcut) hQpos]
    calc
      ((D : ℝ) / 343) ^ β < (q ^ j) ^ β :=
        Real.rpow_lt_rpow (by linarith) hratio hβ
      _ = (367 : ℝ) ^ j := hpower j

end Hilbert16.Paper
