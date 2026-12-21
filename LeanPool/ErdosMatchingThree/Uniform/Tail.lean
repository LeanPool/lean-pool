/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Uniform.Levels
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Tail.lean — binomial tails.

  `tl N m = ∑_{i < m} C(N, i) 2^(N-i)`, so `tl N m / 3^N = P(Bin(N, 1/3) < m)`.   Let r ≥ 2,
    n ≥ 3r + 10√r and N = n - 2.

  * `tail_A`   P(Bin(N, 1/3) < r - 1) < 36/25000
  * `tail_B`   N · P(Bin(N, 1/3) < r - 1) ≤ (468/25000) r
  * `tail_C`   P(Bin(N, 1/3) < r) ≤ 1/2
  * `measure_upC`   if F has at least as many members as the 2-star, its up-closure has measure ≥
    5/9 - (5/9) P(Bin(N, 1/3) < r - 1)

  For the least n the first bound is an exact integer computation if r ≤ 70 (`runTail`,
    in the kernel), and follows from the Chernoff bound
  (`chernoff`) if r ≥ 71.  Larger n: both P and N·P decrease (`tl_mono`, `tl_mul`).
-/

@[expose] public section

open Finset

namespace UniformEMC

/-- `3^N P(Bin(N, 1/3) < m)`. -/
def tl (N m : ℕ) : ℕ := ∑ i ∈ range m, N.choose i * 2 ^ (N - i)

/-! ### Recursions -/

lemma tl_succ (N m : ℕ) : tl (N + 1) (m + 1) = 2 * tl N (m + 1) + tl N m := by
  have h1 : tl (N + 1) (m + 1) = ∑ i ∈ range m, (N + 1).choose (i + 1) * 2 ^ (N - i) + 2 ^ (N + 1)
    := by
    rw [tl, sum_range_succ']
    simp
  have h2 : 2 * tl N (m + 1) = ∑ i ∈ range m, N.choose (i + 1) * 2 ^ (N - i) + 2 ^ (N + 1) := by
    rw [tl, sum_range_succ', mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rcases Nat.lt_or_ge i N with h | h
      · rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · simp [pow_succ]
      ring
  rw [h1, h2, tl, add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ]
  ring

lemma tl_mono_right (N : ℕ) {m m' : ℕ} (h : m ≤ m') : tl N m ≤ tl N m' :=
  sum_le_sum_of_subset (range_subset_range.mpr h)

/-- `P(Bin(N+1) < m) ≤ P(Bin(N) < m)`. -/
lemma tl_mono (N m : ℕ) : tl (N + 1) m ≤ 3 * tl N m := by
  cases m with
  | zero => simp [tl]
  | succ m =>
    rw [tl_succ]
    have := tl_mono_right N (by omega : m ≤ m + 1)
    omega

lemma tl_two (N q : ℕ) : tl (N + 2) (q + 2) = 4 * tl N (q + 2) + 4 * tl N (q + 1) + tl N q := by
  rw [tl_succ (N + 1) (q + 1), tl_succ N (q + 1), tl_succ N q]
  ring

/-- Term by term comparison of `Bin(N+1)` and `Bin(N)`. -/
lemma tl_ratio {N m : ℕ} (h : m ≤ N + 1) : (N + 2 - m) * tl (N + 1) m ≤ 2 * (N + 1) * tl N m := by
  rw [tl, tl, mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have h1 := Nat.choose_mul_succ_eq N i
  have h2 : N + 2 - m ≤ N + 1 - i := by omega
  calc (N + 2 - m) * ((N + 1).choose i * 2 ^ (N + 1 - i)) ≤ (N + 1 - i) * ((N + 1).choose i * 2 ^
    (N + 1 - i)) :=
        Nat.mul_le_mul_right _ h2
    _ = (N + 1).choose i * (N + 1 - i) * 2 ^ (N + 1 - i) := by ring
    _ = N.choose i * (N + 1) * 2 ^ (N + 1 - i) := by rw [← h1]
    _ = 2 * (N + 1) * (N.choose i * 2 ^ (N - i)) := by
        rw [show N + 1 - i = (N - i) + 1 by omega, pow_succ]
        ring

/-- `N · P(Bin(N) < m)` decreases, if `N ≥ 3m - 1`. -/
lemma tl_mul {N m : ℕ} (hN : 2 ≤ N) (h : 3 * m ≤ N + 1) : (N + 1) * tl (N + 1) m ≤ 3 * N * tl N m
    := by
  obtain ⟨K, hK⟩ : ∃ K, N + 2 - m = K ∧ 2 * N + 5 ≤ 3 * K := ⟨_, rfl, by omega⟩
  have h1 := tl_ratio (N := N) (m := m) (by omega)
  rw [hK.1] at h1
  have hK0 : 0 < K := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hK0
  calc K * ((N + 1) * tl (N + 1) m) = (N + 1) * (K * tl (N + 1) m) := by ring
    _ ≤ (N + 1) * (2 * (N + 1) * tl N m) := Nat.mul_le_mul_left _ h1
    _ = 2 * (N + 1) * (N + 1) * tl N m := by ring
    _ ≤ K * (3 * N) * tl N m := by
        refine Nat.mul_le_mul_right _ ?_
        nlinarith [hK.2]
    _ = _ := by ring

/-! ### The Chernoff bound -/

lemma two_exp_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * Real.exp t + Real.exp (-(2 * t)) ≤ 3 *
    Real.exp (t ^ 2) := by
  have a1 := Real.exp_bound' h0 (by linarith) (n := 3) (by norm_num)
  have ht : |-(2 * t)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have a2 := Real.exp_bound (x := -(2 * t)) ht (n := 4) (by norm_num)
  have a3 := Real.quadratic_le_exp_of_nonneg (sq_nonneg t)
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * t)] at a2
  have a4 := (abs_le.mp a2).2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at a1 a4
  norm_num at a1 a4
  have h3 : 0 ≤ t ^ 3 := by positivity
  have h4 : 0 ≤ t ^ 4 := by positivity
  nlinarith

/-- **Chernoff bound**: `P(Bin(N, 1/3) ≤ m) ≤ exp(-(N-3m)²/(4N))`. -/
theorem chernoff {N m : ℕ} (hN : 1 ≤ N) (h : 3 * m ≤ N) : (tl N (m + 1) : ℝ) ≤ 3 ^ N * Real.exp
    (-((N - 3 * m) ^ 2 / (4 * N))) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' : 3 * (m : ℝ) ≤ N := by exact_mod_cast h
  set t : ℝ := (N - 3 * m) / (2 * N) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have t1 : t ≤ 1 / 2 := by
    rw [ht, div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  set y := Real.exp (-(3 * t)) with hy
  have y0 : 0 < y := Real.exp_pos _
  have y1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  -- Markov's inequality, term by term
  have s1 : (tl N (m + 1) : ℝ) * y ^ m ≤ (y + 2) ^ N := by
    rw [add_pow, tl]
    push_cast
    rw [sum_mul]
    refine (sum_le_sum (g := fun i => y ^ i * 2 ^ (N - i) * (N.choose i : ℝ)) fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ =>
        by positivity)
    have hi' : i ≤ m := by rw [mem_range] at hi; omega
    have := pow_le_pow_of_le_one y0.le y1 hi'
    calc (N.choose i : ℝ) * 2 ^ (N - i) * y ^ m ≤ N.choose i * 2 ^ (N - i) * y ^ i :=
      mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have s2 : y + 2 ≤ 3 * Real.exp (-t + t ^ 2) := by
    have e1 : y + 2 = Real.exp (-t) * (2 * Real.exp t + Real.exp (-(2 * t))) := by
      rw [mul_add, mul_left_comm, ← Real.exp_add, ← Real.exp_add, hy]
      have e2 : -t + t = 0 := by ring
      have e3 : -t + -(2 * t) = -(3 * t) := by ring
      rw [e2, e3, Real.exp_zero]
      ring
    rw [e1, Real.exp_add]
    calc Real.exp (-t) * (2 * Real.exp t + Real.exp (-(2 * t))) ≤ Real.exp (-t) * (3 * Real.exp (t
      ^ 2)) :=
          mul_le_mul_of_nonneg_left (two_exp_le t0 t1) (Real.exp_pos _).le
      _ = _ := by ring
  have s3 : (y + 2) ^ N ≤ 3 ^ N * Real.exp (N * (-t + t ^ 2)) := by
    calc (y + 2) ^ N ≤ (3 * Real.exp (-t + t ^ 2)) ^ N := pow_le_pow_left₀ (by positivity) s2 N
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]
  have s4 : y ^ m = Real.exp (-(3 * t * m)) := by
    rw [hy, ← Real.exp_natCast_mul]
    congr 1
    ring
  have s5 : 3 ^ N * Real.exp (N * (-t + t ^ 2)) = 3 ^ N * Real.exp (-((N - 3 * m) ^ 2 / (4 * N))) *
    y ^ m := by
    rw [s4, mul_assoc, ← Real.exp_add]
    congr 2
    rw [ht]
    field_simp
    ring
  exact le_of_mul_le_mul_right ((s1.trans s3).trans s5.le) (pow_pos y0 m)

/-! ### The least n -/

/-- The least `n` with `n ≥ 3r + 10√r` (for `r ≥ 1`). -/
def n0 (r : ℕ) : ℕ := 3 * r + (Nat.sqrt (100 * r - 1) + 1)

lemma n0_le {r n : ℕ} (hr : 1 ≤ r) (h : (3 * r : ℝ) + 10 * Real.sqrt r ≤ n) : n0 r ≤ n := by
  have hs : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have h3 : 3 * r ≤ n := by
    have : (3 * r : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨c, rfl⟩ : ∃ c, n = 3 * r + c := ⟨n - 3 * r, by omega⟩
  have h1 : 10 * Real.sqrt r ≤ c := by
    push_cast at h
    linarith
  have h2 : (100 * r : ℝ) ≤ c ^ 2 := by
    calc (100 * r : ℝ) = (10 * Real.sqrt r) ^ 2
      := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : 100 * r ≤ c * c := by
    rw [← sq]
    exact_mod_cast h2
  have h5 : Nat.sqrt (100 * r - 1) < c := Nat.sqrt_lt.mpr (by omega)
  unfold n0
  omega

/-- An efficient program for `tl`: `c = C(N, i) 2^(N-i)`, and `s` is the previous sum. -/
def tgo (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | f + 1, i, c, s => tgo N f (i + 1) (c * (N - i) / (2 * (i + 1))) (s + c)

lemma tgo_eq (N f : ℕ) : ∀ i s, tgo N f i (N.choose i * 2 ^ (N - i)) s = s + ∑ j ∈ range f,
    N.choose (i + j) * 2 ^ (N - (i + j)) := by
  induction f with
  | zero => simp [tgo]
  | succ f ih =>
    intro i s
    have h1 : N.choose i * 2 ^ (N - i) * (N - i) / (2 * (i + 1)) = N.choose (i + 1) * 2 ^ (N - (i +
      1)) := by
      refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
      rcases Nat.lt_or_ge i N with h | h
      · have := Nat.choose_succ_right_eq N i
        calc N.choose i * 2 ^ (N - i) * (N - i) = N.choose i * (N - i) * 2 ^ (N - i) := by ring
          _ = N.choose (i + 1) * (i + 1) * 2 ^ (N - i) := by rw [this]
          _ = _ := by
            rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ]
            ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < i + 1), show N - i = 0 by omega]
        simp
    rw [tgo, h1, ih, sum_range_succ', add_zero, add_assoc, add_comm (N.choose i * 2 ^ (N - i))]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [show i + 1 + j = i + (j + 1) by ring]

lemma tgo_tl (N m : ℕ) : tgo N m 0 (2 ^ N) 0 = tl N m := by
  have := tgo_eq N m 0 0
  simpa [tl] using this

/-- **The exact values for `r ≤ 70`**, computed by the kernel. -/
theorem runTail : ∀ r < 71, 2 ≤ r → tgo (n0 r - 2) (r - 1) 0 (2 ^ (n0 r - 2)) 0 * 25000 < 36 * 3 ^
    (n0 r - 2) := by decide +kernel

lemma exp_655 : Real.exp (-(131 / 20)) < 36 / 25000 := by
  have h1 := Real.exp_one_gt_d9
  have e1 : Real.exp (131 / 20) = Real.exp 1 ^ 6 * Real.exp (11 / 20) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  have h2 : (1.7289 : ℝ) ≤ Real.exp (11 / 20) := by
    have := Real.sum_le_exp_of_nonneg (x := 11 / 20) (by norm_num) 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have h3 : (2.7182 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have h4 : (25000 / 36 : ℝ) < Real.exp (131 / 20) := by
    rw [e1]
    calc (25000 / 36 : ℝ) < 2.7182 ^ 6 * 1.7289 := by norm_num
      _ ≤ _ := mul_le_mul h3 h2 (by norm_num) (by positivity)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h4 ⊢
  exact h4

/-- The bound at the least `n`. -/
theorem tail_n0 {r : ℕ} (hr : 2 ≤ r) : (tl (n0 r - 2) (r - 1) : ℝ) < 36 / 25000 * 3 ^ (n0 r - 2)
    := by
  rcases Nat.lt_or_ge r 71 with h | h
  · have h1 := runTail r h hr
    rw [tgo_tl] at h1
    have h2 : (tl (n0 r - 2) (r - 1) : ℝ) * 25000 < 36 * 3 ^ (n0 r - 2) := by exact_mod_cast h1
    linarith
  · set c := Nat.sqrt (100 * r - 1) + 1 with hc
    have hN : n0 r - 2 = 3 * r + c - 2 := rfl
    have c1 : 100 * r ≤ c * c := by
      have := Nat.lt_succ_sqrt (100 * r - 1)
      have h' : 100 * r - 1 < c * c := this
      omega
    have c2 : 85 ≤ c := by
      have : 84 ≤ Nat.sqrt (100 * r - 1) := Nat.le_sqrt.mpr (by omega)
      omega
    obtain ⟨m, hm⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [hN, show r - 1 = m + 1 by omega]
    have hC := chernoff (N := 3 * r + c - 2) (m := m) (by omega) (by omega)
    refine lt_of_le_of_lt hC ?_
    rw [mul_comm]
    refine mul_lt_mul_of_pos_right (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) exp_655) (by positivity)
    have rN : ((3 * r + c - 2 : ℕ) : ℝ) = 3 * m + (c + 4) := by
      have : 3 * r + c - 2 = 3 * m + (c + 4) := by omega
      rw [this]
      push_cast
      ring
    have rc : (85 : ℝ) ≤ c := by exact_mod_cast c2
    have rr : 100 * ((m : ℝ) + 2) ≤ c * c := by
      rw [hm] at c1
      exact_mod_cast c1
    have rm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [rN, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith

lemma n0_bounds {r : ℕ} (hr : 2 ≤ r) : 3 * r + 14 ≤ n0 r ∧ n0 r ≤ 13 * r := by
  unfold n0
  have h1 : 14 ≤ Nat.sqrt (100 * r - 1) := Nat.le_sqrt.mpr (by omega)
  have h2 : Nat.sqrt (100 * r - 1) < 10 * r := Nat.sqrt_lt.mpr (by
    have hsub := Nat.sub_lt (show 0 < 100 * r from by omega) one_pos
    nlinarith [Nat.sub_le (100 * r) 1])
  omega

/-! ### All n -/

/-- `P(Bin(N, 1/3) < m)`. -/
noncomputable def Pl (N m : ℕ) : ℝ := tl N m / 3 ^ N

lemma Pl_nonneg (N m : ℕ) : 0 ≤ Pl N m := by unfold Pl; positivity

lemma Pl_anti {N N' m : ℕ} (h : N ≤ N') : Pl N' m ≤ Pl N m := by
  induction N', h using Nat.le_induction with
  | base => exact le_rfl
  | succ N' _ ih =>
    refine le_trans ?_ ih
    have := tl_mono N' m
    have h' : (tl (N' + 1) m : ℝ) ≤ 3 * tl N' m := by exact_mod_cast this
    unfold Pl
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have : (0 : ℝ) < 3 ^ N' := by positivity
    nlinarith

lemma Pl_mul_anti {N N' m : ℕ} (hN : 2 ≤ N) (hm : 3 * m ≤ N + 1) (h : N ≤ N') : N' * Pl N' m ≤ N *
    Pl N m := by
  induction N', h using Nat.le_induction with
  | base => exact le_rfl
  | succ N' hN' ih =>
    refine le_trans ?_ ih
    have := tl_mul (N := N') (m := m) (by omega) (by omega)
    have h' : ((N' : ℝ) + 1) * tl (N' + 1) m ≤ 3 * N' * tl N' m := by exact_mod_cast this
    unfold Pl
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    push_cast
    have : (0 : ℝ) < 3 ^ N' := by positivity
    nlinarith

variable {r n : ℕ}

theorem tail_A (hr : 2 ≤ r) (h : (3 * r : ℝ) + 10 * Real.sqrt r ≤ n) : Pl (n - 2) (r - 1) < 36 /
    25000 := by
  have h1 := n0_le (by omega) h
  refine lt_of_le_of_lt (Pl_anti (Nat.sub_le_sub_right h1 2)) ?_
  unfold Pl
  rw [div_lt_iff₀ (by positivity)]
  exact tail_n0 hr

theorem tail_B (hr : 2 ≤ r) (h : (3 * r : ℝ) + 10 * Real.sqrt r ≤ n) : ((n - 2 : ℕ) : ℝ) * Pl (n -
    2) (r - 1) ≤ 468 / 25000 * r := by
  have h1 := n0_le (by omega) h
  obtain ⟨h2, h3⟩ := n0_bounds hr
  refine (Pl_mul_anti (N := n0 r - 2) (by omega) (by omega) (Nat.sub_le_sub_right h1 2)).trans ?_
  have h4 : Pl (n0 r - 2) (r - 1) ≤ 36 / 25000 := by
    unfold Pl
    rw [div_le_iff₀ (by positivity)]
    exact (tail_n0 hr).le
  have h5 : ((n0 r - 2 : ℕ) : ℝ) ≤ 13 * r := by exact_mod_cast (by omega : n0 r - 2 ≤ 13 * r)
  calc ((n0 r - 2 : ℕ) : ℝ) * Pl (n0 r - 2) (r - 1) ≤ 13 * r * (36 / 25000) :=
    mul_le_mul h5 h4 (Pl_nonneg _ _) (by positivity)
    _ = _ := by ring

theorem tail_C (hr : 2 ≤ r) (h : (3 * r : ℝ) + 10 * Real.sqrt r ≤ n) : Pl (n - 2) r ≤ 1 / 2 := by
  have hA := tail_A hr h
  have hB := tail_B hr h
  have hn := n0_le (by omega) h
  have hn' := (n0_bounds hr).1
  set N := n - 2 with hNdef
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  rw [show q + 2 - 1 = q + 1 by omega] at hA hB
  -- the last term of the sum
  have e1 : Pl N (q + 2) = Pl N (q + 1) + (N.choose (q + 1) * 2 ^ (N - (q + 1)) : ℝ) / 3 ^ N := by
    unfold Pl tl
    rw [sum_range_succ, ← add_div]
    push_cast
    ring
  have e2 : (N.choose (q + 1) * 2 ^ (N - (q + 1)) : ℝ) * (2 * (q + 1)) = N.choose q * 2 ^ (N - q) *
    ((N - q : ℕ) : ℝ) := by
    have h1 := Nat.choose_succ_right_eq N q
    have h2 : (N.choose (q + 1) : ℝ) * (q + 1) = N.choose q * ((N - q : ℕ) : ℝ)
      := by exact_mod_cast h1
    rw [show N - q = (N - (q + 1)) + 1 by omega, pow_succ] at *
    linear_combination (2 * (2 : ℝ) ^ (N - (q + 1))) * h2
  have e3 : (N.choose q * 2 ^ (N - q) : ℝ) ≤ tl N (q + 1) := by
    have : N.choose q * 2 ^ (N - q) ≤ tl N (q + 1) := single_le_sum (f := fun i =>
      N.choose i * 2 ^ (N - i)) (fun _ _ => Nat.zero_le _) (self_mem_range_succ q)
    exact_mod_cast this
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  have e4 : (N.choose (q + 1) * 2 ^ (N - (q + 1)) : ℝ) / 3 ^ N * (2 * (q + 1)) ≤ N * Pl N (q + 1)
    := by
    unfold Pl
    rw [div_mul_eq_mul_div, e2, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h3.le
    have : ((N - q : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N q
    calc (N.choose q * 2 ^ (N - q) : ℝ) * ((N - q : ℕ) : ℝ) ≤ tl N (q + 1) * N :=
      mul_le_mul e3 this (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  set T := (N.choose (q + 1) * 2 ^ (N - (q + 1)) : ℝ) / 3 ^ N
  push_cast at hB
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have e5 : T ≤ 468 / 25000 := by
    by_contra hc
    nlinarith [not_le.mp hc]
  rw [e1]
  linarith

/-! ### The measure of the up-closure -/

lemma sum_choose_range (N K : ℕ) : ∑ j ∈ range K, (N.choose j : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (N -
    j)) = Pl N K := by
  unfold Pl tl
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  rcases Nat.lt_or_ge N j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  · rw [div_pow, div_pow, one_pow]
    have : (3 : ℝ) ^ N = 3 ^ j * 3 ^ (N - j) := by rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp

lemma Pl_full (N : ℕ) {K : ℕ} (h : N < K) : Pl N K = 1 := by
  rw [← sum_choose_range]
  have h1 : ∑ j ∈ range K, (N.choose j : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (N - j)) =
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (N - j)) := by
    symm
    refine sum_subset (range_subset_range.mpr h) fun j _ hj => ?_
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h2 := add_pow (1 / 3 : ℝ) (2 / 3) N
  rw [h1]
  have h3 : ((1 / 3 : ℝ) + 2 / 3) ^ N = 1 := by norm_num
  rw [h3] at h2
  exact Eq.trans (sum_congr rfl fun j _ => by ring) h2.symm

/-- **Kruskal–Katona, measure form.**  A family `F` of `r`-sets with at least as many members as
  the 2-star has an up-closure of measure
at least `5/9 - (5/9) P(Bin(n-2, 1/3) < r-1)`. -/
theorem measure_upC (hr : 2 ≤ r) (hn : r ≤ n) (hn3 : 3 ≤ n) {F : Finset (Finset (Fin n))} (hF : ∀ S
    ∈ F, #S = r)
    (hc : n.choose r - (n - 2).choose r ≤ #F) : 5 / 9 - 5 / 9 * Pl (n - 2) (r - 1) ≤ Ex (ind (upC
      F)) := by
  set U := upC F with hU
  have up := isUpperSet_upC F
  -- level r
  have cr : #(co U r) ≤ (n - 2).choose r := by
    have h1 := card_level U r
    have h2 : U.filter (fun S => #S = r) = F := by
      ext S
      rw [mem_filter]
      constructor
      · rintro ⟨h3, h4⟩
        exact (mem_upC_of_card hF h4).mp h3
      · exact fun h3 => ⟨(mem_upC_of_card hF (hF S h3)).mpr h3, hF S h3⟩
    rw [h2, Fintype.card_fin] at h1
    omega
  have cj : ∀ j, r ≤ j → (n.choose j : ℝ) - (n - 2).choose j ≤ #(U.filter fun S => #S = j) := by
    intro j hj
    have h1 := co_le_choose (M := n - 2) (by omega) (by omega) up cr hj
    have h2 := card_level U j
    rw [Fintype.card_fin] at h2
    have h3 : (n.choose j : ℝ) = #(U.filter fun S => #S = j) + #(co U j)
      := by exact_mod_cast h2.symm
    have h4 : (#(co U j) : ℝ) ≤ (n - 2).choose j := by exact_mod_cast h1
    linarith
  set w : ℕ → ℝ := fun j => (1 / 3) ^ j * (2 / 3) ^ (n - j) with hw
  have w0 : ∀ j, 0 ≤ w j := fun j => by simp only [hw]; positivity
  have h1 : ∑ j ∈ range (n + 1), ((n.choose j : ℝ) - (n - 2).choose j) * w j - ∑ j ∈ range r,
    ((n.choose j : ℝ) - (n - 2).choose j) * w j ≤
      Ex (ind U) := by
    have hle : ∀ j, ((n - 2).choose j : ℝ) ≤ n.choose j := fun j => by
      exact_mod_cast Nat.choose_le_choose j (Nat.sub_le n 2)
    rw [Ex_ind_levels, ← sum_range_add_sum_Ico _ (by omega : r ≤ n + 1), add_sub_cancel_left]
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (cj j (mem_Ico.mp hj).1) (w0
      j)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (w0 j)
  -- the two sums
  have h2 : ∀ K, ∑ j ∈ range K, ((n.choose j : ℝ) - (n - 2).choose j) * w j = Pl n K - 4 / 9 * Pl
    (n - 2) K := by
    intro K
    rw [← sum_choose_range, ← sum_choose_range, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases Nat.lt_or_ge (n - 2) j with h | h
    · rw [Nat.choose_eq_zero_of_lt h]
      simp [hw]
    · simp only [hw]
      rw [show n - j = (n - 2 - j) + 2 by omega, pow_add]
      ring
  rw [h2, h2, Pl_full n (Nat.lt_succ_self n), Pl_full (n - 2) (by omega)] at h1
  -- the recursion
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  rw [show N + 2 - 2 = N by omega, show q + 2 - 1 = q + 1 by omega] at *
  have h3 : Pl (N + 2) (q + 2) - 4 / 9 * Pl N (q + 2) ≤ 5 / 9 * Pl N (q + 1) := by
    have e1 := tl_two N q
    have e2 := tl_mono_right N (by omega : q ≤ q + 1)
    have e1' : (tl (N + 2) (q + 2) : ℝ) = 4 * tl N (q + 2) + 4 * tl N (q + 1) + tl N q
      := by exact_mod_cast e1
    have e2' : (tl N q : ℝ) ≤ tl N (q + 1) := by exact_mod_cast e2
    unfold Pl
    have h3 : (0 : ℝ) < 3 ^ N := by positivity
    have e3 : (tl (N + 2) (q + 2) : ℝ) / 3 ^ (N + 2) - 4 / 9 * (tl N (q + 2) / 3 ^ N) = (4 * tl N
      (q + 1) + tl N q) / (9 * 3 ^ N) := by
      rw [e1', pow_add]
      field_simp
      ring
    rw [e3, ← mul_div_assoc, div_le_div_iff₀ (by positivity) h3]
    nlinarith
  linarith

end UniformEMC
