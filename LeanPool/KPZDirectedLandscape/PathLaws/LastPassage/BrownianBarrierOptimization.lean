/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTimeBarrier

/-! Deterministic quadratic optimization for the Brownian barrier. -/

@[expose] public section

namespace PathLaws.DL

-- Elementary log and power bounds near one.
/-- The logarithm in the short-slice barrier is controlled linearly near one
(`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route Step 6). -/
theorem brownian_barrier_log_near_one (M q : ℝ) (hM : 1 ≤ M)
    (hq : (1 / 2 : ℝ) ≤ q) :
    Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q|)
      ≤ 8 * M * |q - 1| := by
  have hMp : 0 < M := by linarith
  have hqp : 0 < q := by linarith
  have hroot : (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) ≤ 2 * M := by
    have hbase : M ^ (3 : ℕ) + 1 ≤ (2 * M) ^ (3 : ℕ) := by nlinarith [sq_nonneg (M - 1)]
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ M ^ (3 : ℕ) + 1) hbase
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hr : ((2 * M) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 2 * M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * M)]
      norm_num
    rwa [hr] at h
  have hlog : |Real.log q| ≤ 2 * |q - 1| := by
    by_cases hq1 : 1 ≤ q
    · rw [abs_of_nonneg (Real.log_nonneg hq1), abs_of_nonneg (by linarith : 0 ≤ q - 1)]
      have h := Real.log_le_sub_one_of_pos hqp
      linarith
    · have hq1' : q ≤ 1 := le_of_not_ge hq1
      rw [abs_of_nonpos (Real.log_nonpos hqp.le hq1'), abs_of_nonpos (by linarith : q - 1 ≤ 0)]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hqp)
      rw [Real.log_inv] at h
      have hinv : q⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hqp).2 (by linarith)
      have hprod : 0 ≤ (2 - q⁻¹) * (1 - q) := mul_nonneg (by linarith) (by linarith)
      have heq : q⁻¹ * q = 1 := inv_mul_cancel₀ (ne_of_gt hqp)
      nlinarith
  have hx : 0 ≤ 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q| := by positivity
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
    |Real.log q| by linarith)
  have hp := mul_le_mul hroot hlog (abs_nonneg _) (by positivity : 0 ≤ 2 * M)
  nlinarith only [hl, hp]

-- Near-one regime.
/-- The short-slice logarithmic term is absorbed by the quadratic near one
(`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route Step 6). -/
theorem brownian_barrier_near_one (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q : ℝ, 1 ≤ M → (1 / 2 : ℝ) ≤ q → q ≤ 2 →
      q * b * (Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
        |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
      (1 / 2 : ℝ) * M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) + C := by
  refine ⟨2 * b + 128 * b ^ 2, by positivity, ?_⟩
  intro M q hM hq hq2
  let L := Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q|)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    have : 0 ≤ 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q| := by positivity
    linarith
  have hLb : L ≤ 8 * M * |q - 1| := brownian_barrier_log_near_one M q hM hq
  have hp : L ^ ((2 : ℝ) / 3) ≤ 1 + L := by
    by_cases h : L ≤ 1
    · have hh := Real.rpow_le_one hL h (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
    · have hh := Real.rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      linarith
  have hp0 : 0 ≤ L ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hL _
  have hqb : q * b ≤ 2 * b := by nlinarith
  have hmain := mul_le_mul hqb hp hp0 (by positivity : 0 ≤ 2 * b)
  have hLbb := mul_le_mul_of_nonneg_left hLb (show 0 ≤ 2 * b by positivity)
  have hs := sq_nonneg (M * |q - 1| - 16 * b)
  have habs : |q - 1| ^ (2 : ℕ) = (q - 1) ^ (2 : ℕ) := sq_abs _
  dsimp [L] at hmain
  nlinarith only [hmain, hLbb, hs, habs]

-- Exterior regime near zero.
/-- The short-slice logarithmic term is absorbed for small nonnegative ratios
(`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route Step 6). -/
theorem brownian_barrier_small (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q : ℝ, 1 ≤ M → 0 ≤ q → q ≤ (1 / 2 : ℝ) →
      q * b * (Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
        |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
      (1 / 2 : ℝ) * M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) + C := by
  refine ⟨b + 32 * b ^ 2, by positivity, ?_⟩
  intro M q hM hq hq2
  have hMp : 0 < M := by linarith
  have hroot : (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) ≤ 2 * M := by
    have hbase : M ^ (3 : ℕ) + 1 ≤ (2 * M) ^ (3 : ℕ) := by nlinarith [sq_nonneg (M - 1)]
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ M ^ (3 : ℕ) + 1) hbase
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hr : ((2 * M) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 2 * M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * M)]
      norm_num
    rwa [hr] at h
  have hqlog : q * |Real.log q| ≤ 1 := by
    rcases eq_or_lt_of_le hq with rfl | hqp
    · simp only [Real.log_zero, abs_zero, mul_zero, zero_le_one]
    · rw [abs_of_nonpos (Real.log_nonpos hqp.le (by linarith : q ≤ 1))]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hqp)
      rw [Real.log_inv] at h
      have hh := mul_le_mul_of_nonneg_left h hq
      have he : q * q⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hqp)
      nlinarith only [hh, he, hq]
  let L := Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q|)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    have : 0 ≤ 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q| := by positivity
    linarith
  have hp : L ^ ((2 : ℝ) / 3) ≤ 1 + L := by
    by_cases h : L ≤ 1
    · have hh := Real.rpow_le_one hL h (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
    · have hh := Real.rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      linarith
  have hLbound : L ≤ 4 * M * |Real.log q| := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
      |Real.log q| by positivity)
    have hh := mul_le_mul_of_nonneg_right hroot (abs_nonneg (Real.log q))
    dsimp [L]
    nlinarith only [hl, hh]
  have hqL : q * L ≤ 4 * M := by
    have hh := mul_le_mul_of_nonneg_left hLbound hq
    have hh' := mul_le_mul_of_nonneg_left hqlog (show 0 ≤ 4 * M by positivity)
    nlinarith only [hh, hh']
  have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hq hb)
  have hqLb := mul_le_mul_of_nonneg_left hqL hb
  have hqb : q * b ≤ b := by nlinarith
  have hsq := sq_nonneg (M - 16 * b)
  have hqdist : (1 / 4 : ℝ) ≤ (q - 1) ^ (2 : ℕ) := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hquart := mul_le_mul_of_nonneg_left hqdist (sq_nonneg M)
  dsimp [L] at hmul
  nlinarith only [hmul, hqLb, hqb, hsq, hquart]

-- Exterior regime at large ratios.
/-- The short-slice logarithmic term is absorbed for large ratios
(`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route Step 6). -/
theorem brownian_barrier_large (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q : ℝ, 1 ≤ M → 2 ≤ q →
      q * b * (Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
        |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
      (1 / 2 : ℝ) * M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) + C := by
  let k := b + 256 * b ^ 2
  refine ⟨4 * k ^ 2, by positivity, ?_⟩
  intro M q hM hq
  have hMp : 0 < M := by linarith
  have hqp : 0 < q := by linarith
  have hroot : (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) ≤ 2 * M := by
    have hbase : M ^ (3 : ℕ) + 1 ≤ (2 * M) ^ (3 : ℕ) := by nlinarith [sq_nonneg (M - 1)]
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ M ^ (3 : ℕ) + 1) hbase
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hr : ((2 * M) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 2 * M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * M)]
      norm_num
    rwa [hr] at h
  have hlog : |Real.log q| ≤ 2 * Real.sqrt q := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ q))]
    have h := Real.log_le_rpow_div hqp.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  let L := Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q|)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    have : 0 ≤ 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q| := by positivity
    linarith
  have hp : L ^ ((2 : ℝ) / 3) ≤ 1 + L := by
    by_cases h : L ≤ 1
    · have hh := Real.rpow_le_one hL h (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
    · have hh := Real.rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      linarith
  have hLbound : L ≤ 8 * M * Real.sqrt q := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
      |Real.log q| by positivity)
    have hh := mul_le_mul hroot hlog (abs_nonneg _) (by positivity : 0 ≤ 2 * M)
    dsimp [L]
    nlinarith only [hl, hh]
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ q * b by positivity)
  have hLb := mul_le_mul_of_nonneg_left hLbound (show 0 ≤ q * b by positivity)
  have hs := sq_nonneg (M * q / 4 - 16 * b * Real.sqrt q)
  have hsqrt := Real.sq_sqrt hqp.le
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have ht := sq_nonneg (M * q / 4 - 2 * k)
  have hMq : q ≤ M * q := by nlinarith
  have hdist : q ^ (2 : ℕ) / 4 ≤ (q - 1) ^ (2 : ℕ) := by nlinarith [sq_nonneg (q - 2)]
  have hquart := mul_le_mul_of_nonneg_left hdist (sq_nonneg M)
  dsimp [L] at hmul
  dsimp [k] at ht ⊢
  nlinarith only [hmul, hLb, hs, hsqrt, ht, hMq, hk, hquart]

-- Quadratic optimization.
/-- The quadratic part of the short-slice bound, corresponding to the zero
logarithmic coefficient in `P:cross-prob`, `L:tail-lpp`, `E:ln-1`, and
Brownian tail route Step 6. -/
theorem brownian_barrier_quadratic (d : ℝ) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q m : ℝ, 1 ≤ M → 0 ≤ q → 0 ≤ m →
      - (1 / 2 : ℝ) * M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) + q * (d + m) ≤
        C + m + m ^ (2 : ℕ) / M ^ (2 : ℕ) := by
  refine ⟨d + d ^ 2, by positivity, ?_⟩
  intro M q m hM _ _
  have hMp : 0 < M := by linarith
  have hMne : M ≠ 0 := ne_of_gt hMp
  have hsq := sq_nonneg (M * (q - 1) - (d + m) / M)
  have hdiv : (d + m) / M = d / M + m / M := by ring
  have hdm := sq_nonneg (d / M - m / M)
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hd_bound : d ^ 2 / M ^ 2 ≤ d ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < M ^ 2)).2
    nlinarith [sq_nonneg d]
  have hdiv2 : (d / M) ^ 2 = d ^ 2 / M ^ 2 := by field_simp
  have hdiv3 : (m / M) ^ 2 = m ^ 2 / M ^ 2 := by field_simp
  have hcross : M * (q - 1) * (d / M + m / M) = (q - 1) * (d + m) := by
    field_simp
  rw [hdiv] at hsq
  nlinarith only [hsq, hcross, hdm, hd_bound, hdiv2, hdiv3]

-- Uniform logarithmic absorption and quadratic optimization.
/-- The short-slice logarithmic correction is uniformly absorbed by half of
its quadratic penalty (`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail
route Step 6). -/
theorem brownian_barrier_log_optimization (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q : ℝ, 1 ≤ M → 0 ≤ q →
      q * b * (Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
        |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
      (1 / 2 : ℝ) * M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) + C := by
  obtain ⟨C₁, hC₁, hsmall⟩ := brownian_barrier_small b hb
  obtain ⟨C₂, hC₂, hnear⟩ := brownian_barrier_near_one b hb
  obtain ⟨C₃, hC₃, hlarge⟩ := brownian_barrier_large b hb
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro M q hM hq
  by_cases hqsmall : q ≤ (1 / 2 : ℝ)
  · have h := hsmall M q hM hq hqsmall
    linarith only [h, hC₂, hC₃]
  · by_cases hqnear : q ≤ 2
    · have h := hnear M q hM (le_of_lt (lt_of_not_ge hqsmall)) hqnear
      linarith only [h, hC₁, hC₃]
    · have h := hlarge M q hM (le_of_lt (lt_of_not_ge hqnear))
      linarith only [h, hC₁, hC₂]

/-- The optimized short-slice barrier is bounded uniformly in the scale and
ratio (`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route Step 6). -/
theorem brownian_barrier_optimization (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q m : ℝ, 1 ≤ M → 0 ≤ q → 0 ≤ m →
      - M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) +
        q * (d + m + b * (Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
          |Real.log q|)) ^ ((2 : ℝ) / 3)) ≤
      C + m + m ^ (2 : ℕ) / M ^ (2 : ℕ) := by
  obtain ⟨C₁, hC₁, hlog⟩ := brownian_barrier_log_optimization b hb
  obtain ⟨C₂, hC₂, hquad⟩ := brownian_barrier_quadratic d hd
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro M q m hM hq hm
  have h₁ := hlog M q hM hq
  have h₂ := hquad M q m hM hq hm
  nlinarith only [h₁, h₂]

end PathLaws.DL
end
