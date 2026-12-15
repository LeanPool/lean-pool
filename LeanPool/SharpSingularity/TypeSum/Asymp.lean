/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Summation over support sizes

Two elementary asymptotic estimates used to sum the per-type bounds of Sections 2 and 5
over the support size `k` of a type (the number of count vectors of support `k` is at most
`(M n)^k / (k!)²` with `M ≍ n`):

* for `k ≤ n / log n` the sum of `(A n²)^k / (k!)²` is `exp(o(n))`;
* for `k > n / log n` an extra factor `(D (log n)^j n^{-η})^k` makes the sum `O(e^{-cn})`.
-/

@[expose] public section

namespace SharpSingularity

open Filter Topology Finset

/-- `log x ≤ ε x` eventually. -/
theorem eventually_log_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with x hx hx0
  rw [div_lt_iff₀ hx0] at hx
  linarith

/-- `log (n+1) ≤ ε n` eventually. -/
theorem eventually_log_succ_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) ≤ ε * n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_log_le_mul (by positivity : 0 < ε / 2)),
    eventually_ge_atTop 1] with n hn hn1
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  nlinarith

/-- `(a + 2 log y) / y ≤ ε` eventually. -/
theorem eventually_const_add_log_div_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, (a + 2 * Real.log y) / y ≤ ε := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have h2 : Tendsto (fun y : ℝ => a / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun y : ℝ => a / y + 2 * (Real.log y / y)) atTop (𝓝 0) := by
    simpa using h2.add (h1.const_mul 2)
  filter_upwards [h3.eventually (gt_mem_nhds hε)] with y hy
  have : (a + 2 * Real.log y) / y = a / y + 2 * (Real.log y / y) := by ring
  rw [this]; exact hy.le

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- One term of the small-support sum. -/
theorem small_term_le {A L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hAL : 1 ≤ A * L ^ 2) {k : ℕ}
    (hk : (k : ℝ) ≤ x / L) :
    (A * x ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) ≤
      (A * L ^ 2) ^ (x / L) * Real.exp (x / L) ^ 2 := by
  set lam := x / L with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hx hL.le
  have hx2 : A * x ^ 2 = A * L ^ 2 * lam ^ 2 := by
    rw [hlam]; field_simp
  have heq : (A * x ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) =
      (A * L ^ 2) ^ k * (lam ^ k / k.factorial) ^ 2 := by
    rw [hx2]; ring
  rw [heq]
  have h1 : (A * L ^ 2) ^ k ≤ (A * L ^ 2) ^ lam := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hAL hk
  have h2 : (lam ^ k / k.factorial) ^ 2 ≤ Real.exp lam ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.pow_div_factorial_le_exp _ hlam0 k) 2
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Small supports.** -/
theorem small_support_sum {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n / Real.log n),
      (A * (n : ℝ) ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) ≤ Real.exp (c * n) := by
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (max 1 (1 / A)),
    tendsto_log_nat.eventually
      (eventually_const_add_log_div_le (Real.log A + 2) (by positivity : 0 < c / 2)),
    eventually_log_succ_le (by positivity : 0 < c / 2)] with n hL hP hlog
  set L := Real.log n with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLA : 1 / A ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAL : 1 ≤ A * L ^ 2 := by
    have : 1 ≤ A * L := by rw [div_le_iff₀ hA] at hLA; linarith
    nlinarith
  set lam := (n : ℝ) / L with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hn0 hL0.le
  set b := (A * L ^ 2) ^ lam * Real.exp lam ^ 2 with hb
  have hsum : ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n / L),
      (A * (n : ℝ) ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) ≤ ((n : ℝ) + 1) * b := by
    refine (sum_le_card_nsmul _ _ b fun k hk =>
      small_term_le hL0 hn0 hAL (mem_filter.mp hk).2).trans ?_
    rw [nsmul_eq_mul]
    have : (((range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n / L)).card : ℝ) ≤ (n : ℝ) + 1 := by
      have := card_filter_le (range (n + 1)) (fun k : ℕ => (k : ℝ) ≤ n / L)
      rw [card_range] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  refine hsum.trans ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hAL0 : 0 < A * L ^ 2 := by positivity
  rw [hb, ← Real.exp_log hn1, Real.rpow_def_of_pos hAL0, sq (Real.exp lam), ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul hA.ne' (by positivity), Real.log_pow]
  have hP' : (n : ℝ) * ((Real.log A + 2 + 2 * Real.log L) / L) ≤ (n : ℝ) * (c / 2) :=
    mul_le_mul_of_nonneg_left hP hn0
  have hid : (Real.log A + ((2 : ℕ) : ℝ) * Real.log L) * lam + (lam + lam) =
      (n : ℝ) * ((Real.log A + 2 + 2 * Real.log L) / L) := by
    rw [hlam]; push_cast; field_simp; ring
  push_cast at hid ⊢
  linarith

/-- One term of the large-support sum. -/
theorem large_term_le {A D η j x : ℝ} (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) (hx : 0 ≤ x)
    (hL : 0 < Real.log x) {k : ℕ} (hk : x / Real.log x < k)
    (hb : Real.exp 1 ^ 2 * A * D * Real.log x ^ (j + 2) ≤ x ^ (η / 2)) :
    (A * x ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) * (D * Real.log x ^ j * x ^ (-η)) ^ k ≤
      Real.exp (-(η / 2 * x)) := by
  set L := Real.log x with hLdef
  have hx1 : 1 < x := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hx h
    linarith
  have hx0 : 0 < x := by linarith
  have hk0 : (0 : ℝ) < k := lt_trans (div_pos hx0 hL) hk
  have hxk : x < k * L := by rwa [div_lt_iff₀ hL] at hk
  have he := Real.exp_pos 1
  -- `k! ≥ (k/e)^k`
  have hfact : ((k : ℝ) / Real.exp 1) ^ k ≤ k.factorial := by
    have h := Real.pow_div_factorial_le_exp _ hk0.le k
    rw [← Real.exp_one_pow, div_le_iff₀ (by positivity)] at h
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hfact2 : (((k : ℝ) / Real.exp 1) ^ k) ^ 2 ≤ (k.factorial : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfact 2
  have hLj : 0 ≤ L ^ j := Real.rpow_nonneg hL.le j
  have hxe : 0 ≤ x ^ (-η) := Real.rpow_nonneg hx0.le _
  have step1 : (A * x ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) * (D * L ^ j * x ^ (-η)) ^ k ≤
      (A * x ^ 2) ^ k / ((((k : ℝ) / Real.exp 1) ^ k) ^ 2) * (D * L ^ j * x ^ (-η)) ^ k := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfact2
  have step2 : (A * x ^ 2) ^ k / ((((k : ℝ) / Real.exp 1) ^ k) ^ 2) *
      (D * L ^ j * x ^ (-η)) ^ k =
      (A * x ^ 2 / ((k : ℝ) / Real.exp 1) ^ 2 * (D * L ^ j * x ^ (-η))) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← div_pow, ← mul_pow]
  -- the base is at most `x^{-η/2}`
  have hsq : x ^ 2 / (k : ℝ) ^ 2 ≤ L ^ 2 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ hk0]; linarith
  have hbase_eq : A * x ^ 2 / ((k : ℝ) / Real.exp 1) ^ 2 * (D * L ^ j * x ^ (-η)) =
      (Real.exp 1 ^ 2 * A * D * L ^ j * x ^ (-η)) * (x ^ 2 / (k : ℝ) ^ 2) := by
    field_simp
  have hLj2 : L ^ j * L ^ 2 = L ^ (j + 2) := by
    rw [Real.rpow_add hL, Real.rpow_two]
  have hxη : x ^ (η / 2) * x ^ (-η) = x ^ (-(η / 2)) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hbase : A * x ^ 2 / ((k : ℝ) / Real.exp 1) ^ 2 * (D * L ^ j * x ^ (-η)) ≤
      x ^ (-(η / 2)) := by
    rw [hbase_eq]
    calc (Real.exp 1 ^ 2 * A * D * L ^ j * x ^ (-η)) * (x ^ 2 / (k : ℝ) ^ 2)
        ≤ (Real.exp 1 ^ 2 * A * D * L ^ j * x ^ (-η)) * L ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Real.exp 1 ^ 2 * A * D * L ^ (j + 2)) * x ^ (-η) := by rw [← hLj2]; ring
      _ ≤ x ^ (η / 2) * x ^ (-η) := mul_le_mul_of_nonneg_right hb hxe
      _ = x ^ (-(η / 2)) := hxη
  have step3 : (A * x ^ 2 / ((k : ℝ) / Real.exp 1) ^ 2 * (D * L ^ j * x ^ (-η))) ^ k ≤
      (x ^ (-(η / 2))) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  have step4 : (x ^ (-(η / 2))) ^ k = Real.exp (L * (-(η / 2) * k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
  refine step1.trans (step2 ▸ step3.trans (le_of_eq step4) |>.trans ?_)
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-- **Large supports.** -/
theorem large_support_sum {A D η j : ℝ} (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => n / Real.log n < (k : ℝ)),
        (A * (n : ℝ) ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) *
          (D * Real.log n ^ j * (n : ℝ) ^ (-η)) ^ k ≤ Real.exp (-(c * n)) := by
  refine ⟨η / 4, by positivity, ?_⟩
  have hC : 0 < Real.exp 1 ^ 2 * A * D := by positivity
  have hO := (isLittleO_log_rpow_rpow_atTop (j + 2) (by positivity : 0 < η / 2)).bound
    (by positivity : 0 < 1 / (Real.exp 1 ^ 2 * A * D))
  have hb : ∀ᶠ x : ℝ in atTop,
      Real.exp 1 ^ 2 * A * D * Real.log x ^ (j + 2) ≤ x ^ (η / 2) := by
    filter_upwards [hO, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    rw [mul_comm (1 / _) _, ← div_eq_mul_one_div, le_div_iff₀ hC] at hx
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_log_nat.eventually_gt_atTop 0,
    eventually_log_succ_le (by positivity : 0 < η / 4)] with n hbn hL hlog
  have hterm : ∀ k ∈ (range (n + 1)).filter (fun k : ℕ => n / Real.log n < (k : ℝ)),
      (A * (n : ℝ) ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) *
        (D * Real.log n ^ j * (n : ℝ) ^ (-η)) ^ k ≤ Real.exp (-(η / 2 * n)) :=
    fun k hk => large_term_le hA hD hη (Nat.cast_nonneg n) hL (mem_filter.mp hk).2 hbn
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard : (((range (n + 1)).filter (fun k : ℕ => n / Real.log n < (k : ℝ))).card : ℝ) ≤
      (n : ℝ) + 1 := by
    have := card_filter_le (range (n + 1)) (fun k : ℕ => n / Real.log n < (k : ℝ))
    rw [card_range] at this
    exact_mod_cast this
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (((range (n + 1)).filter (fun k : ℕ => n / Real.log n < (k : ℝ))).card : ℝ) *
        Real.exp (-(η / 2 * n))
      ≤ ((n : ℝ) + 1) * Real.exp (-(η / 2 * n)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (Real.log ((n : ℝ) + 1) + -(η / 2 * n)) := by
        rw [Real.exp_add, Real.exp_log hn1]
    _ ≤ Real.exp (-(η / 4 * n)) := Real.exp_le_exp.mpr (by linarith)

end SharpSingularity
