/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReference
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceDeficit

/-! Deterministic bounds for the global centered long-slice estimate. -/

@[expose] public section

namespace PathLaws.DL

/-- The anchor displacement and positivity bounds in the global long-slice
estimate; see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem long_slice_anchor_bounds (b H x y a n : ℝ)
    (hb : 0 < b) (hH : 1 / b ≤ H) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (ha : 0 ≤ a) (hn : 0 < n)
    (hsmall : 2 * a * (2 * b + 1) ≤ 1 / (2 * b)) :
    1 / (2 * b) ≤ H + 2 * (y - x) * a ∧
    |(H + 2 * (y - x) * a) - (H + 1 / n)| ≤ 4 * b * a + 1 / n := by
  -- The displacement is controlled uniformly by the endpoint bounds.
  have hdiff : |y - x| ≤ 2 * b := by
    have h := abs_sub y x
    linarith only [h, hx, hy]
  have hprod : |2 * (y - x) * a| ≤ 4 * b * a := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ha]
    nlinarith only [mul_le_mul_of_nonneg_right hdiff ha]
  have hsize : 4 * b * a ≤ 1 / (2 * b) := by
    nlinarith only [hsmall, ha]
  have hbhalf : 1 / (2 * b) + 1 / (2 * b) = 1 / b := by
    field_simp; ring
  constructor
  · -- The size assumption keeps the physical anchor away from zero.
    have hlow := neg_abs_le (2 * (y - x) * a)
    linarith only [hlow, hprod, hsize, hH, hbhalf]
  · -- Compare the physical anchor with the reference duration H + 1/n.
    have hinv : 0 ≤ 1 / n := by positivity
    have h := abs_sub (2 * (y - x) * a) (1 / n)
    rw [abs_of_nonneg hinv] at h
    have heq : (H + 2 * (y - x) * a) - (H + 1 / n) =
        2 * (y - x) * a - 1 / n := by ring
    rw [heq]
    linarith only [h, hprod]

/-- Near the reference duration, the logarithmic barrier is controlled by the
scaled distance; this specializes `brownian_slice_log_near_reference`. -/
private theorem long_slice_log_near (P z : ℝ) (hP : 0 ≤ P) (hz : (1 / 2 : ℝ) ≤ z) :
    Real.log (1 + 2 * P * |Real.log z|) ≤ 4 * (P * |z - 1|) := by
  -- Apply the accepted logarithmic bound at the square-root time ratio.
  have h := brownian_slice_log_near_reference (2 * P) z (by positivity) hz
  nlinarith only [h]

/-- Below half the reference ratio, the weighted logarithm is controlled by
the scaled distance, using `brownian_slice_log_small_ratio`. -/
private theorem long_slice_log_small (P z : ℝ) (hP : 0 ≤ P)
    (hz : 0 < z) (hzhalf : z ≤ 1 / 2) :
    z * (Real.log (1 + 2 * P * |Real.log z|)) ^ ((2 : ℝ) / 3) ≤
      (4 * (P * |z - 1|)) ^ ((2 : ℝ) / 3) + 3 := by
  -- The square-root prefactor from the accepted bound dominates z.
  have hz1 : z ≤ 1 := by linarith
  have hs : z ≤ Real.sqrt z := by
    have hs0 := Real.sqrt_nonneg z
    have hsq := Real.sq_sqrt hz.le
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 + 2 * P * |Real.log z|) := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg (Real.log z)]
  have hweighted := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hlog0 ((2 : ℝ) / 3))
  have hsmall := brownian_slice_log_small_ratio (2 * P) z (by positivity) hz hz1
  -- Since z ≤ 1/2, the distance from one controls the row scale P.
  have hdist : 2 * P ≤ 4 * (P * |z - 1|) := by
    rw [abs_of_nonpos (show z - 1 ≤ 0 by linarith)]
    nlinarith [mul_nonneg hP (show 1 - 2 * z ≥ 0 by linarith)]
  have hbase : Real.log (1 + 2 * P) ≤ 4 * (P * |z - 1|) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * P by positivity)
    linarith only [h, hdist]
  have hpow := Real.rpow_le_rpow (Real.log_nonneg (by linarith : 1 ≤ 1 + 2 * P))
    hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
  linarith only [hweighted, hsmall, hpow]

/-- The quadratic shape penalty absorbs the logarithmic power in the global
long-slice estimate; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
private theorem long_slice_absorb_log_power (q k : ℝ) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    k * (4 * q) ^ ((2 : ℝ) / 3) ≤ q ^ 2 / 2 + k * (1 + 32 * k) := by
  let x := (4 * q) ^ ((2 : ℝ) / 3)
  have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  -- The cube of the logarithmic power is the square of the distance.
  have hcube : x ^ (3 : ℕ) = 16 * q ^ 2 := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * q)]
    norm_num
    ring
  by_cases hsmall : x ≤ 1 + 32 * k
  · -- In the bounded region absorb the term into the constant.
    have hm := mul_le_mul_of_nonneg_left hsmall hk
    nlinarith [sq_nonneg q]
  · -- Beyond the threshold the quadratic penalty dominates.
    have hlarge : 1 + 32 * k ≤ x := le_of_not_ge hsmall
    have hsq : 32 * k ≤ x ^ 2 := by
      nlinarith [sq_nonneg (x - 1), mul_nonneg hk (show 0 ≤ x by linarith)]
    have hm := mul_le_mul_of_nonneg_right hsq hx
    have hc : 0 ≤ k * (1 + 32 * k) := mul_nonneg hk (by positivity)
    nlinarith only [hm, hcube, hc]

/-- A bounded time ratio gives one logarithmic envelope in both cases, using
`brownian_slice_log_near_reference` and `brownian_slice_log_small_ratio`. -/
private theorem long_slice_weighted_log (P z M : ℝ) (hP : 0 ≤ P)
    (hz : 0 < z) (hM : 1 ≤ M) (hzM : z ≤ M) :
    z * (Real.log (1 + 2 * P * |Real.log z|)) ^ ((2 : ℝ) / 3) ≤
      M * (4 * (P * |z - 1|)) ^ ((2 : ℝ) / 3) + 3 := by
  by_cases hzhalf : (1 / 2 : ℝ) ≤ z
  · -- Near one, the unweighted logarithm is bounded by the scaled distance.
    have hlog0 : 0 ≤ Real.log (1 + 2 * P * |Real.log z|) := by
      apply Real.log_nonneg
      nlinarith [abs_nonneg (Real.log z)]
    have hp := Real.rpow_le_rpow hlog0 (long_slice_log_near P z hP hzhalf)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hm := mul_le_mul_of_nonneg_left hp hz.le
    have hn := mul_le_mul_of_nonneg_right hzM
      (Real.rpow_nonneg (show 0 ≤ 4 * (P * |z - 1|) by positivity) ((2 : ℝ) / 3))
    linarith only [hm, hn]
  · -- At small ratios the time prefactor absorbs the logarithmic singularity.
    have hs := long_slice_log_small P z hP hz (le_of_not_ge hzhalf)
    have hp : 0 ≤ (4 * (P * |z - 1|)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg (by positivity) _
    nlinarith only [hs, hp, mul_nonneg (show 0 ≤ M - 1 by linarith) hp]

/-- The shape penalty and logarithmic fluctuation yield a uniform upper
envelope, as in `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
private theorem long_slice_envelope (P z M B m : ℝ) (hP : 0 ≤ P)
    (hz : 0 < z) (hM : 1 ≤ M) (hzM : z ≤ M) (hB : 0 ≤ B) (hm : 0 ≤ m) :
    -(P * |z - 1|) ^ 2 +
      z * (m + B * (Real.log (1 + 2 * P * |Real.log z|)) ^ ((2 : ℝ) / 3)) ≤
      M * m + 3 * B + (B * M) * (1 + 32 * (B * M)) := by
  -- Bound the level and the weighted logarithm uniformly in the time ratio.
  have hw := long_slice_weighted_log P z M hP hz hM hzM
  have hl := mul_le_mul_of_nonneg_right hzM hm
  have hb := mul_le_mul_of_nonneg_left hw hB
  -- Absorb the remaining fractional power into half the shape penalty.
  have hq : 0 ≤ P * |z - 1| := mul_nonneg hP (abs_nonneg _)
  have ha := long_slice_absorb_log_power (P * |z - 1|) (B * M) hq (by positivity)
  nlinarith only [hl, hb, ha, sq_nonneg (P * |z - 1|)]

/-- The exact centered shape identity in `runs/DL-PUBLIC-SLICE-447/spec.md`,
Quantitative estimates, holds also for zero duration. -/
private theorem long_slice_shape_identity (n H ρ T : ℝ) (hn : 0 < n)
    (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hρH : ρ = H + 1 / n) :
    2 * Real.sqrt ((n * ρ) * T) - Real.sqrt n * (H + T) =
      -Real.sqrt n * (Real.sqrt T - Real.sqrt ρ) ^ 2 + 1 / Real.sqrt n := by
  -- Factor the Brownian shape into the three nonnegative square roots.
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hn2 := Real.sq_sqrt hn.le
  have hρ2 := Real.sq_sqrt hρ
  have hT2 := Real.sq_sqrt hT
  have hshape : Real.sqrt ((n * ρ) * T) =
      Real.sqrt n * Real.sqrt ρ * Real.sqrt T := by
    rw [Real.sqrt_mul (mul_nonneg hn.le hρ), Real.sqrt_mul hn.le]
  have hinv : Real.sqrt n / n = 1 / Real.sqrt n := by
    field_simp
    nlinarith only [hn2]
  -- Complete the square and account for the extra row.
  rw [hshape]
  have hadj : Real.sqrt n * (1 / n) = 1 / Real.sqrt n := by
    simpa only [mul_one_div] using hinv
  have hmρ := congrArg (fun v : ℝ => Real.sqrt n * v) hρH
  have hmT := congrArg (fun v : ℝ => Real.sqrt n * v) hT2
  have hmR := congrArg (fun v : ℝ => Real.sqrt n * v) hρ2
  nlinarith only [hmρ, hmT, hmR, hadj]

/-- The reference duration and bounded time ratio in the global long-slice
estimate are controlled by b; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem long_slice_reference_bounds (b H n T : ℝ) (hb : 0 < b)
    (hn : 1 ≤ n) (hHlo : 1 / b ≤ H) (hHhi : H ≤ 2 * b)
    (hTlo : 0 ≤ T) (hThi : T ≤ 6 * b) :
    1 / b ≤ H + 1 / n ∧ H + 1 / n ≤ 2 * b + 1 ∧
      Real.sqrt (T / (H + 1 / n)) ≤ 1 + 6 * b ^ 2 := by
  have hnpos : 0 < n := by linarith
  have hinv : 0 ≤ 1 / n := by positivity
  have hinv1 : 1 / n ≤ 1 := (div_le_one hnpos).2 hn
  have hlo : 1 / b ≤ H + 1 / n := by linarith
  have hhi : H + 1 / n ≤ 2 * b + 1 := by linarith
  have hρ : 0 < H + 1 / n := lt_of_lt_of_le (by positivity) hlo
  -- Multiply the lower reference bound by b to bound the reciprocal ratio.
  have hbρ : 1 ≤ b * (H + 1 / n) := by
    have hh := mul_le_mul_of_nonneg_left hlo hb.le
    have he : b * (1 / b) = 1 := by field_simp
    linarith only [hh, he]
  have hratio : T / (H + 1 / n) ≤ 6 * b ^ 2 := by
    apply (div_le_iff₀ hρ).2
    have hh := mul_le_mul_of_nonneg_left hbρ (show 0 ≤ 6 * b by positivity)
    nlinarith only [hThi, hh]
  -- The square root is bounded by one plus its nonnegative argument.
  have hr0 : 0 ≤ T / (H + 1 / n) := div_nonneg hTlo hρ.le
  have hs := Real.sq_sqrt hr0
  have hs0 := Real.sqrt_nonneg (T / (H + 1 / n))
  refine ⟨hlo, hhi, ?_⟩
  nlinarith only [hratio, hs, hs0, sq_nonneg (Real.sqrt (T / (H + 1 / n)) - 1)]

/-- The relative log-time in `brownian_slice_reference_bounds` is twice the
logarithm of the square-root ratio at positive durations. -/
private theorem long_slice_log_ratio (T ρ : ℝ) (hT : 0 < T) (hρ : 0 < ρ) :
    |Real.log (T / ρ)| = 2 * |Real.log (Real.sqrt (T / ρ))| := by
  -- Use the square-root logarithm identity and take absolute values.
  have hratio : 0 ≤ T / ρ := (div_pos hT hρ).le
  rw [Real.log_sqrt hratio, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Rationalizing the square roots bounds the anchor shape penalty in
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
private theorem long_slice_sqrt_penalty (b V ρ : ℝ) (hb : 0 < b)
    (hV : 0 ≤ V) (hρ : 1 / (2 * b) ≤ ρ) :
    (Real.sqrt V - Real.sqrt ρ) ^ 2 ≤ 2 * b * (V - ρ) ^ 2 := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hV2 := Real.sq_sqrt hV
  have hρ2 := Real.sq_sqrt hρ0
  -- The square of the sum in the rationalized denominator is at least ρ.
  have hden : ρ ≤ (Real.sqrt V + Real.sqrt ρ) ^ 2 := by
    nlinarith only [hV2, hρ2, hV,
      mul_nonneg (Real.sqrt_nonneg V) (Real.sqrt_nonneg ρ)]
  have hbρ : 1 ≤ 2 * b * ρ := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 2 * b)).mp hρ
  have hden' : 1 ≤ 2 * b * (Real.sqrt V + Real.sqrt ρ) ^ 2 :=
    hbρ.trans (mul_le_mul_of_nonneg_left hden (by positivity))
  -- Multiply by the squared difference before cancelling the denominator.
  have hm := mul_le_mul_of_nonneg_right hden'
    (sq_nonneg (Real.sqrt V - Real.sqrt ρ))
  have hid : (Real.sqrt V + Real.sqrt ρ) ^ 2 *
      (Real.sqrt V - Real.sqrt ρ) ^ 2 = (V - ρ) ^ 2 := by
    calc
      _ = ((Real.sqrt V) ^ 2 - (Real.sqrt ρ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hV2, hρ2]
  simpa only [one_mul, mul_assoc, hid] using hm

/-- The normalized anchor shape is uniformly bounded, using the anchor
displacement in `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem long_slice_anchor_penalty (b H x y n : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hH : 1 / b ≤ H)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hsmall : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)) :
    n ^ ((2 : ℝ) / 3) *
      (Real.sqrt (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) -
        Real.sqrt (H + 1 / n)) ^ 2 ≤ 2 * b * (4 * b + 1) ^ 2 := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have ha : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  have hbounds := long_slice_anchor_bounds b H x y _ n hb hH hx hy ha hn0 hsmall
  have hρ : 1 / (2 * b) ≤ H + 1 / n := by
    have hhalf : 1 / (2 * b) ≤ 1 / b := by
      have he : 1 / (2 * b) + 1 / (2 * b) = 1 / b := by field_simp; ring
      linarith only [he, (show 0 ≤ 1 / (2 * b) by positivity)]
    exact hhalf.trans (hH.trans (le_add_of_nonneg_right (by positivity)))
  -- The row correction 1/n is no larger than the spatial scale n^(-1/3).
  have hinv : 1 / n ≤ n ^ (-(1 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1 : ℝ) ≤ -1 / 3)
    simpa only [Real.rpow_neg_one, one_div] using h
  have hd : |(H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) - (H + 1 / n)| ≤
      (4 * b + 1) * n ^ (-(1 : ℝ) / 3) := by
    linarith only [hbounds.2, hinv]
  have hd2 := mul_self_le_mul_self (abs_nonneg _) hd
  simp only [← sq, sq_abs] at hd2
  have hpen := long_slice_sqrt_penalty b _ _ hb
    (le_trans (by positivity) hbounds.1) hρ
  -- Multiplication by n^(2/3) cancels the squared displacement scale exactly.
  have hcancel : n ^ ((2 : ℝ) / 3) * (n ^ (-(1 : ℝ) / 3)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  have hs := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 2 * b by positivity)
  have ht := mul_le_mul_of_nonneg_left (hpen.trans hs)
    (Real.rpow_nonneg hn0.le ((2 : ℝ) / 3))
  calc
    _ ≤ n ^ ((2 : ℝ) / 3) * (2 * b *
        (((4 * b + 1) * n ^ (-(1 : ℝ) / 3)) ^ 2)) := ht
    _ = 2 * b * (4 * b + 1) ^ 2 *
        (n ^ ((2 : ℝ) / 3) * (n ^ (-(1 : ℝ) / 3)) ^ 2) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- The physical fluctuation scale has the normalized form used in
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
private theorem long_slice_fluctuation_scale (n ρ T : ℝ) (hn : 0 < n)
    (hρ : 0 < ρ) :
    n ^ ((1 : ℝ) / 6) * Real.sqrt T * (n * ρ) ^ (-(1 : ℝ) / 6) =
      ρ ^ ((1 : ℝ) / 3) * Real.sqrt (T / ρ) := by
  -- Separate the row count from the reference duration in the power.
  have hroot : Real.sqrt T = Real.sqrt ρ * Real.sqrt (T / ρ) := by
    rw [← Real.sqrt_mul hρ.le, mul_div_cancel₀ T hρ.ne']
  have hncan : n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  have hρcan : Real.sqrt ρ * ρ ^ (-(1 : ℝ) / 6) = ρ ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hρ]
    norm_num
  rw [Real.mul_rpow hn.le hρ.le, hroot]
  calc
    _ = (n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6)) *
        (Real.sqrt ρ * ρ ^ (-(1 : ℝ) / 6)) * Real.sqrt (T / ρ) := by ring
    _ = _ := by rw [hncan, hρcan, one_mul]

/-- The centered shape in normalized variables is exactly the quadratic
penalty of `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
private theorem long_slice_normalized_shape (n H ρ T : ℝ) (hn : 0 < n)
    (hρ : 0 < ρ) (hT : 0 ≤ T) (hρH : ρ = H + 1 / n) :
    n ^ ((1 : ℝ) / 6) *
      (2 * Real.sqrt ((n * ρ) * T) - Real.sqrt n * (H + T)) =
      -ρ ^ ((1 : ℝ) / 3) *
        ((n * ρ) ^ ((1 : ℝ) / 3) * |Real.sqrt (T / ρ) - 1|) ^ 2 +
          n ^ (-(1 : ℝ) / 3) := by
  -- Factor the square-root displacement at the reference duration.
  have hroot : Real.sqrt T = Real.sqrt ρ * Real.sqrt (T / ρ) := by
    rw [← Real.sqrt_mul hρ.le, mul_div_cancel₀ T hρ.ne']
  have hdiff : (Real.sqrt T - Real.sqrt ρ) ^ 2 =
      ρ * (Real.sqrt (T / ρ) - 1) ^ 2 := by
    rw [hroot]
    calc
      _ = (Real.sqrt ρ) ^ 2 * (Real.sqrt (T / ρ) - 1) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hρ.le]
  have hnc : n ^ ((1 : ℝ) / 6) * Real.sqrt n = n ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    norm_num
  have hnadj : n ^ ((1 : ℝ) / 6) / Real.sqrt n = n ^ (-(1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
    norm_num
  -- Combining the powers recovers the squared scaled distance q².
  have hcoef : ρ ^ ((1 : ℝ) / 3) * ((n * ρ) ^ ((1 : ℝ) / 3)) ^ 2 =
      n ^ ((2 : ℝ) / 3) * ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hn.le hρ.le)]
    norm_num
    rw [Real.mul_rpow hn.le hρ.le]
    calc
      _ = n ^ ((2 : ℝ) / 3) * (ρ ^ ((1 : ℝ) / 3) * ρ ^ ((2 : ℝ) / 3)) := by ring
      _ = _ := by rw [← Real.rpow_add hρ]; norm_num
  rw [long_slice_shape_identity n H ρ T hn hρ.le hT hρH, hdiff]
  simp only [mul_pow, sq_abs]
  have hcoef' := congrArg (fun a : ℝ => a * (Real.sqrt (T / ρ) - 1) ^ 2) hcoef
  have hnc' := congrArg (fun a : ℝ => a * ρ * (Real.sqrt (T / ρ) - 1) ^ 2) hnc
  have hnadj' : n ^ ((1 : ℝ) / 6) * (1 / Real.sqrt n) = n ^ (-(1 : ℝ) / 3) := by
    simpa only [mul_one_div] using hnadj
  nlinarith only [hcoef', hnc', hnadj']

/-- The accepted positive-time barrier gives a uniform centered upper bound,
by `brownian_slice_reference_bounds` and the two logarithmic cases above. -/
theorem long_slice_centered_upper (n H ρ T v B m M : ℝ)
    (hn : 0 < n) (hρ : 0 < ρ) (hT : 0 < T) (hρH : ρ = H + 1 / n)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hM : 1 ≤ M)
    (hzM : Real.sqrt (T / ρ) ≤ M)
    (hv : v ≤ 2 * Real.sqrt ((n * ρ) * T) +
      Real.sqrt T * (n * ρ) ^ (-(1 : ℝ) / 6) *
        (m + B * (Real.log (1 + (n * ρ) ^ ((1 : ℝ) / 3) *
          |Real.log (T / ρ)|)) ^ ((2 : ℝ) / 3))) :
    n ^ ((1 : ℝ) / 6) * (v - Real.sqrt n * (H + T)) ≤
      ρ ^ ((1 : ℝ) / 3) *
        (M * m + 3 * B + (B * M) * (1 + 32 * (B * M))) +
          n ^ (-(1 : ℝ) / 3) := by
  -- Put the physical barrier on the same normalized scale as the shape.
  have hmul := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hn.le ((1 : ℝ) / 6))
  have hshape := long_slice_normalized_shape n H ρ T hn hρ hT.le hρH
  have hscale := long_slice_fluctuation_scale n ρ T hn hρ
  have hlog := long_slice_log_ratio T ρ hT hρ
  have hlogarg : (n * ρ) ^ ((1 : ℝ) / 3) * |Real.log (T / ρ)| =
      2 * (n * ρ) ^ ((1 : ℝ) / 3) * |Real.log (Real.sqrt (T / ρ))| := by
    rw [hlog]
    ring
  rw [hlogarg] at hmul
  -- Near one use the Lipschitz log bound; below half the time factor absorbs
  -- the singularity. In both cases the quadratic shape absorbs q^(2/3).
  have henv := long_slice_envelope ((n * ρ) ^ ((1 : ℝ) / 3))
    (Real.sqrt (T / ρ)) M B m (Real.rpow_nonneg (by positivity) _)
    (Real.sqrt_pos.mpr (div_pos hT hρ)) hM hzM hB hm
  have henv' := mul_le_mul_of_nonneg_left henv (Real.rpow_nonneg hρ.le ((1 : ℝ) / 3))
  have hscale' := congrArg (fun a : ℝ => a *
    (m + B * (Real.log (1 + 2 * (n * ρ) ^ ((1 : ℝ) / 3) *
      |Real.log (Real.sqrt (T / ρ))|)) ^ ((2 : ℝ) / 3))) hscale
  nlinarith only [hmul, hshape, henv', hscale']

/-- The one-point lower barrier yields the centered lower anchor in
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem long_slice_centered_lower (n H ρ V v m : ℝ)
    (hn : 0 < n) (hρ : 0 < ρ) (hV : 0 ≤ V) (hρH : ρ = H + 1 / n)
    (hv : 2 * Real.sqrt ((n * ρ) * V) -
      Real.sqrt V * (n * ρ) ^ (-(1 : ℝ) / 6) * m ≤ v) :
    -n ^ ((2 : ℝ) / 3) * (Real.sqrt V - Real.sqrt ρ) ^ 2 -
      ρ ^ ((1 : ℝ) / 3) * Real.sqrt (V / ρ) * m ≤
        n ^ ((1 : ℝ) / 6) * (v - Real.sqrt n * (H + V)) := by
  -- Multiply the accepted one-point lower bound by the positive DOV scale.
  have hmul := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hn.le ((1 : ℝ) / 6))
  have hshape := long_slice_shape_identity n H ρ V hn hρ.le hV hρH
  have hscale := long_slice_fluctuation_scale n ρ V hn hρ
  have hnc : n ^ ((1 : ℝ) / 6) * Real.sqrt n = n ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    norm_num
  -- Retain the bounded shape penalty and discard the positive row correction.
  have hshape' := congrArg (fun a : ℝ => n ^ ((1 : ℝ) / 6) * a) hshape
  have hscale' := congrArg (fun a : ℝ => a * m) hscale
  have hnc' := congrArg (fun a : ℝ => a * (Real.sqrt V - Real.sqrt ρ) ^ 2) hnc
  have hcorr : 0 ≤ n ^ ((1 : ℝ) / 6) * (1 / Real.sqrt n) := by positivity
  nlinarith only [hmul, hshape', hscale', hnc', hcorr]

/-- The collapsed prefix has a nonpositive centered value by
`prefixSliceValue_zero`, including the endpoint in the global upper estimate. -/
theorem long_slice_centered_zero {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (p : ℕ+) (ℓ : ℤ) (A n H : ℝ) (hn : 0 ≤ n) (hH : 0 ≤ H) (ω : Ω) :
    n ^ ((1 : ℝ) / 6) *
      (prefixSliceValue B p ℓ A 0 ω - Real.sqrt n * (H + (0 : ℝ))) ≤ 0 := by
  -- The physical value vanishes; only the nonpositive deterministic center remains.
  rw [prefixSliceValue_zero]
  simp only [add_zero, zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hn _)
    (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg n) hH))

/-- The coefficients in the long-slice envelope and anchor are bounded using
`long_slice_anchor_bounds` and `long_slice_reference_bounds`. -/
theorem long_slice_uniform_scales (b H x y n : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hHlo : 1 / b ≤ H) (hHhi : H ≤ 2 * b)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hsmall : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)) :
    (H + 1 / n) ^ ((1 : ℝ) / 3) ≤ 2 + 2 * b ∧
    Real.sqrt ((H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) / (H + 1 / n)) ≤
      1 + b * (2 * b + 1 / (2 * b)) := by
  have hn0 : 0 < n := by linarith
  have ha : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  have hanchor := long_slice_anchor_bounds b H x y _ n hb hHlo hx hy ha hn0 hsmall
  have href := long_slice_reference_bounds b H n 0 hb hn hHlo hHhi (by norm_num) (by positivity)
  have hρ : 0 < H + 1 / n := lt_of_lt_of_le (by positivity) href.1
  constructor
  · -- A cube root is at most one plus its nonnegative argument.
    have hp : (H + 1 / n) ^ ((1 : ℝ) / 3) ≤ 1 + (H + 1 / n) := by
      by_cases hs : H + 1 / n ≤ 1
      · have hh := Real.rpow_le_one hρ.le hs (by norm_num : (0 : ℝ) ≤ 1 / 3)
        linarith only [hh, hρ]
      · have hh := Real.rpow_le_self_of_one_le (le_of_not_ge hs)
          (by norm_num : (1 : ℝ) / 3 ≤ 1)
        linarith only [hh]
    linarith only [hp, href.2.1]
  · -- The smallness assumption bounds the anchor displacement above H.
    have hd : |y - x| ≤ 2 * b := by
      have hh := abs_sub y x
      linarith only [hh, hx, hy]
    have hdisp : 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ≤ 1 / (2 * b) := by
      have hh := le_abs_self (y - x)
      have hm := mul_le_mul_of_nonneg_right (show y - x ≤ 2 * b by linarith) ha
      nlinarith only [hm, hsmall, ha]
    have hV : H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ≤ 2 * b + 1 / (2 * b) := by
      linarith only [hdisp, hHhi]
    have hbρ : 1 ≤ b * (H + 1 / n) := by
      have hh := mul_le_mul_of_nonneg_left href.1 hb.le
      have he : b * (1 / b) = 1 := by field_simp
      linarith only [hh, he]
    have hR : 0 ≤ 2 * b + 1 / (2 * b) := by positivity
    have hratio : (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) / (H + 1 / n) ≤
        b * (2 * b + 1 / (2 * b)) := by
      apply (div_le_iff₀ hρ).2
      have hh := mul_le_mul_of_nonneg_left hbρ hR
      nlinarith only [hh, hV]
    have hr0 : 0 ≤ (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) / (H + 1 / n) :=
      div_nonneg (le_trans (by positivity) hanchor.1) hρ.le
    have hs := Real.sq_sqrt hr0
    have hs0 := Real.sqrt_nonneg ((H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) / (H + 1 / n))
    nlinarith only [hratio, hs, hs0,
      sq_nonneg (Real.sqrt ((H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) / (H + 1 / n)) - 1)]

/-- A uniform upper envelope and lower anchor combine into a linear level
bound, using the deterministic estimates of `long_slice_centered_upper` and
`long_slice_centered_lower`. -/
theorem long_slice_combine_levels (a r P s M K C S D m U V : ℝ)
    (ha : 0 ≤ a) (har : a ≤ C) (hr : 0 ≤ r) (hrs : r ≤ S)
    (hP0 : 0 ≤ P) (hP : P ≤ D) (hs : s ≤ 1) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hm : 1 ≤ m) (hU : U ≤ a * (M * m + K) + s)
    (hV : -P - a * r * m ≤ V) :
    U - V ≤ (1 + D + C * (M + K + S)) * (1 + m) := by
  -- Bound each coefficient by its uniform constant before combining them.
  have hC : 0 ≤ C := le_trans ha har
  have hS : 0 ≤ S := le_trans hr hrs
  have hm0 : 0 ≤ m := by linarith
  have hupper := mul_le_mul_of_nonneg_right har (show 0 ≤ M * m + K by positivity)
  have hratio := mul_le_mul_of_nonneg_left hrs ha
  have hratio' := mul_le_mul_of_nonneg_right hratio hm0
  have hcs := mul_le_mul_of_nonneg_right har hS
  have hcs' := mul_le_mul_of_nonneg_right hcs hm0
  have hD : 0 ≤ D := le_trans hP0 hP
  have hDm := mul_nonneg hD hm0
  have hCKm := mul_nonneg (mul_nonneg hC hK) hm0
  nlinarith only [hupper, hratio', hcs', hU, hV, hP, hs, hm, hC, hM, hK, hS,
    mul_nonneg hC hK, mul_nonneg hC hM, mul_nonneg hC hS, hDm, hCKm]

end PathLaws.DL
end
