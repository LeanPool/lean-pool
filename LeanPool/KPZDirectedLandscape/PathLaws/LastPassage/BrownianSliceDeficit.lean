/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBarrierOptimization

/-! Deterministic estimates for adjacent Brownian slices. -/

@[expose] public section

namespace PathLaws.DL

/-- Rationalization of the square-root deficit, used in the localization
calculation in `runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`; see also
`brownian_global_log_time_barrier` for the accompanying barrier. -/
theorem brownian_slice_sqrt_deficit (u β : ℝ) (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    (u - β) ^ 2 ≤ 4 * (β + |u - β|) * (Real.sqrt u - Real.sqrt β) ^ 2 := by
  -- Rationalize the difference of square roots.
  have hu2 := Real.sq_sqrt hu
  have hβ2 := Real.sq_sqrt hβ
  have hsu := Real.sqrt_nonneg u
  have hsβ := Real.sqrt_nonneg β
  have habs : u ≤ β + |u - β| := by
    have := le_abs_self (u - β)
    linarith
  have habs0 := abs_nonneg (u - β)
  have hden : (Real.sqrt u + Real.sqrt β) ^ 2 ≤ 4 * (β + |u - β|) := by
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt β)]
  have hmul := mul_le_mul_of_nonneg_right hden (sq_nonneg (Real.sqrt u - Real.sqrt β))
  have hid : (u - β) ^ 2 = (Real.sqrt u + Real.sqrt β) ^ 2 *
      (Real.sqrt u - Real.sqrt β) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt u * Real.sqrt β)]
  linarith


/-- The scale algebra in the localization calculation in
`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, accompanying
`brownian_global_log_time_barrier`. -/
theorem brownian_slice_scale_algebra (x e d S : ℝ)
    (hx : 0 ≤ x) (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hS : 0 ≤ S)
    (hxe : 1 ≤ x * e) (hxd : e ≤ x * d)
    (hdef : d ^ 2 ≤ 4 * (e ^ 3 + d) * S) :
    x * d / e / 8 ≤ x ^ 2 * S := by
  -- The two scale assumptions control both terms in the denominator.
  have he2 : e ^ 2 ≤ e := by nlinarith
  have hed : e ^ 3 ≤ x * e * d := by
    have h := mul_le_mul_of_nonneg_left hxd he.le
    nlinarith
  have hdd : d ≤ x * e * d := by
    have h := mul_le_mul_of_nonneg_right hxe hd
    nlinarith
  have hden : e ^ 3 + d ≤ 2 * x * e * d := by linarith
  have hmul := mul_le_mul_of_nonneg_right hden (show 0 ≤ 4 * S by positivity)
  have hbound : d ^ 2 ≤ 8 * x * e * d * S := by nlinarith
  have hdpos : 0 < d := by
    by_contra h
    have : d = 0 := le_antisymm (le_of_not_gt h) hd
    subst d
    simp only [mul_zero] at hxd
    linarith
  have hcancel : d ≤ 8 * x * e * S := by
    nlinarith
  have hmul' := mul_le_mul_of_nonneg_left hcancel hx
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2
  apply (div_le_iff₀ he).2
  nlinarith


/-- The quantitative shape deficit in `runs/DL-PUBLIC-SLICE-447/spec.md`,
`L:calculation`, paired with `brownian_global_log_time_barrier`. -/
theorem brownian_slice_shape_deficit (N θ v : ℝ) (hN : 1 ≤ N)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hscale : 1 ≤ N * min θ (1 - θ))
    (hQ : 1 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
      (min θ (1 - θ)) ^ ((1 : ℝ) / 3)) :
    N ^ ((1 : ℝ) / 3) * |v - θ| /
        (min θ (1 - θ)) ^ ((1 : ℝ) / 3) / 8 ≤
      N ^ ((2 : ℝ) / 3) * ((Real.sqrt v - Real.sqrt θ) ^ 2 +
        (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2) := by
  let η := min θ (1 - θ)
  let x := N ^ ((1 : ℝ) / 3)
  let e := η ^ ((1 : ℝ) / 3)
  let d := |v - θ|
  let S := (Real.sqrt v - Real.sqrt θ) ^ 2 +
    (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2
  have hη : 0 < η := lt_min hθ (by linarith)
  have hη1 : η ≤ 1 := le_trans (min_le_left _ _) (le_of_lt hθ1)
  have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have he : 0 < e := Real.rpow_pos_of_pos hη _
  have he1 : e ≤ 1 := by
    dsimp [e]
    exact Real.rpow_le_one hη.le hη1 (by norm_num)
  have he3 : e ^ (3 : ℕ) = η := by
    dsimp [e]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]
    norm_num
  have hx2 : x ^ (2 : ℕ) = N ^ ((2 : ℝ) / 3) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ N)]
    norm_num
  have hxe : 1 ≤ x * e := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hscale
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.one_rpow, Real.mul_rpow (by linarith : 0 ≤ N) hη.le] at h
    exact h
  have hxd : e ≤ x * d := by
    have := (le_div_iff₀ he).mp hQ
    simpa only [one_mul] using this
  -- Use the summand whose reference fraction is η.
  have hdef : d ^ 2 ≤ 4 * (e ^ 3 + d) * S := by
    rw [he3]
    by_cases h : θ ≤ 1 - θ
    · have hmin : η = θ := min_eq_left h
      have hr := brownian_slice_sqrt_deficit v θ hv.1 hθ.le
      have hother := sq_nonneg (Real.sqrt (1 - v) - Real.sqrt (1 - θ))
      have hcoef : 0 ≤ 4 * (θ + d) := by dsimp [d]; positivity
      rw [hmin]
      dsimp [d, S] at *
      have hprod := mul_nonneg hcoef hother
      have habsq := sq_abs (v - θ)
      nlinarith
    · have hmin : η = 1 - θ := min_eq_right (le_of_not_ge h)
      have hr := brownian_slice_sqrt_deficit (1 - v) (1 - θ) (by linarith [hv.2]) (by linarith)
      have habs : |(1 - v) - (1 - θ)| = |v - θ| := by
        have : (1 - v) - (1 - θ) = -(v - θ) := by ring
        rw [this, abs_neg]
      rw [habs] at hr
      have hother := sq_nonneg (Real.sqrt v - Real.sqrt θ)
      have hcoef : 0 ≤ 4 * (1 - θ + d) := by dsimp [d]; positivity
      rw [hmin]
      dsimp [d, S] at *
      have hprod := mul_nonneg hcoef hother
      have habsq := sq_abs (v - θ)
      nlinarith
  have h := brownian_slice_scale_algebra x e d S hx.le he he1 (abs_nonneg _)
    (by dsimp [S]; positivity) hxe hxd hdef
  rw [hx2] at h
  exact h


private theorem slice_abs_log (q : ℝ) (hq : (1 / 2 : ℝ) ≤ q) :
    |Real.log q| ≤ 2 * |q - 1| := by
  have hqp : 0 < q := by linarith
  -- Control the logarithm by the distance from the reference fraction.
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
  exact hlog

/-- The near-reference logarithm estimate in `runs/DL-PUBLIC-SLICE-447/spec.md`,
`L:calculation`, for the logarithmic factor of
`brownian_global_log_time_barrier`. -/
theorem brownian_slice_log_near_reference (a q : ℝ) (ha : 0 ≤ a)
    (hq : (1 / 2 : ℝ) ≤ q) :
    Real.log (1 + a * |Real.log q|) ≤ 2 * a * |q - 1| := by
  -- Apply log(1+t) ≤ t with the nonnegative multiplier.
  have harg : 0 ≤ a * |Real.log q| := mul_nonneg ha (abs_nonneg _)
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + a * |Real.log q| by linarith)
  have hm := mul_le_mul_of_nonneg_left (slice_abs_log q hq) ha
  linarith


/-- The literal logarithmic barrier vanishes at a zero duration, as required by
`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, for the expression in
`brownian_global_log_time_barrier`. The limit is taken through positive ratios. -/
theorem brownian_slice_barrier_ratio_zero (a B lam : ℝ) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) :
    Filter.Tendsto (fun q : ℝ => Real.sqrt q *
      (lam + B * (Real.log (1 + a * |Real.log q|)) ^ ((2 : ℝ) / 3)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- A linear majorant for the outer power leaves only sqrt(q) times |log q|.
  have hmajor (q : ℝ) :
      (Real.log (1 + a * |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
        1 + a * |Real.log q| := by
    have ht : 0 ≤ a * |Real.log q| := mul_nonneg ha (abs_nonneg _)
    have hL : 0 ≤ Real.log (1 + a * |Real.log q|) :=
      Real.log_nonneg (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + a * |Real.log q| by linarith)
    by_cases h : Real.log (1 + a * |Real.log q|) ≤ 1
    · have hp := Real.rpow_le_one hL h (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
    · have hp := Real.rpow_le_self_of_one_le (le_of_not_ge h)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
      linarith
  have hs : Filter.Tendsto (fun q : ℝ => Real.sqrt q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl : Filter.Tendsto (fun q : ℝ => Real.sqrt q * |Real.log q|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero
      (by norm_num : (0 : ℝ) < 1 / 2)).abs
    simpa only [abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_zero, mul_comm] using h
  -- Both terms of the majorant tend to zero through positive ratios.
  have hm := (hs.mul_const (lam + B)).add (hl.mul_const (B * a))
  simp only [zero_mul, zero_add] at hm
  apply squeeze_zero (fun q => mul_nonneg (Real.sqrt_nonneg q)
    (add_nonneg hlam (mul_nonneg hB (Real.rpow_nonneg
      (Real.log_nonneg (by nlinarith [mul_nonneg ha (abs_nonneg (Real.log q))])) _))))
    (fun q => ?_) hm
  have hp := mul_le_mul_of_nonneg_left (hmajor q) hB
  have hsq := Real.sqrt_nonneg q
  nlinarith only [mul_le_mul_of_nonneg_left hp hsq]

/-- The reference-time rescaled literal barrier has continuous zero extension
at `u = 0` (`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, and
`brownian_global_log_time_barrier`). No logarithm at zero is used in the limit. -/
theorem brownian_slice_barrier_zero (N β B lam : ℝ) (hN : 0 ≤ N)
    (hβ : 0 < β) (hB : 0 ≤ B) (hlam : 0 ≤ lam) :
    Filter.Tendsto (fun u : ℝ => β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
      (lam + B * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
        |Real.log (u / β)|)) ^ ((2 : ℝ) / 3)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- Positive division preserves approach from the right.
  have hr : Filter.Tendsto (fun u : ℝ => u / β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [zero_div] using
        (show Filter.Tendsto (fun u : ℝ => u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) from
          nhdsWithin_le_nhds).div_const β
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_pos hu hβ
  have ha : 0 ≤ (N * β) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg hN hβ.le) _
  have h := ((brownian_slice_barrier_ratio_zero
    ((N * β) ^ ((1 : ℝ) / 3)) B lam ha hB hlam).comp hr).const_mul
      (β ^ ((1 : ℝ) / 3))
  simpa only [mul_zero, mul_assoc, Function.comp_apply] using h


/-- The small-ratio logarithm is absorbed by the square-root prefactor in
`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, for the literal logarithm
of `brownian_global_log_time_barrier`. -/
theorem brownian_slice_log_small_ratio (a q : ℝ) (ha : 0 ≤ a)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    Real.sqrt q * (Real.log (1 + a * |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
      (Real.log (1 + a)) ^ ((2 : ℝ) / 3) + 3 := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs1 : Real.sqrt q ≤ 1 := (Real.sqrt_le_one).mpr hq1
  have hlog : |Real.log q| = -Real.log q :=
    abs_of_nonpos (Real.log_nonpos hq.le hq1)
  -- At a small ratio, splitting the logarithm separates the scale from time.
  have hqlog : q * |Real.log q| ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hq.le
    have hi := mul_inv_cancel₀ hq.ne'
    rw [hlog]
    nlinarith only [hm, hi, hq.le]
  have harg : 1 + a * |Real.log q| ≤ (1 + a) / q := by
    apply (le_div_iff₀ hq).mpr
    have hm := mul_le_mul_of_nonneg_left hqlog ha
    nlinarith only [hm, hq1]
  have hsplit : Real.log (1 + a * |Real.log q|) ≤
      Real.log (1 + a) + |Real.log q| := by
    have h := Real.log_le_log
      (show 0 < 1 + a * |Real.log q| by positivity) harg
    rw [Real.log_div (by positivity : (1 : ℝ) + a ≠ 0) hq.ne'] at h
    rw [hlog] at h ⊢
    linarith only [h]
  have hLa : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log (1 + a * |Real.log q|) :=
    Real.log_nonneg (by nlinarith [mul_nonneg ha (abs_nonneg (Real.log q))])
  have hp := Real.rpow_le_rpow hL hsplit (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hadd := Real.rpow_add_le_add_rpow hLa (abs_nonneg (Real.log q))
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
  -- The remaining logarithmic singularity is uniformly bounded after sqrt(q).
  have hslog : Real.sqrt q * |Real.log q| ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, Real.log_sqrt hq.le] at h
    have hm := mul_le_mul_of_nonneg_left h hs.le
    have hi := mul_inv_cancel₀ hs.ne'
    rw [hlog]
    nlinarith only [hm, hi, hs.le]
  have hpabs : |Real.log q| ^ ((2 : ℝ) / 3) ≤ 1 + |Real.log q| := by
    by_cases h : |Real.log q| ≤ 1
    · have hp' := Real.rpow_le_one (abs_nonneg (Real.log q)) h
        (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith [abs_nonneg (Real.log q)]
    · have hp' := Real.rpow_le_self_of_one_le (le_of_not_ge h)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
      linarith
  have htime := mul_le_mul_of_nonneg_left hpabs hs.le
  have hscale := mul_le_mul_of_nonneg_right hs1 (Real.rpow_nonneg hLa ((2 : ℝ) / 3))
  have hsum := mul_le_mul_of_nonneg_left (le_trans hp hadd) hs.le
  nlinarith only [htime, hscale, hsum, hslog, hs1]


private theorem slice_weighted_log_div (x Q : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hQ : 0 ≤ Q) :
    Real.sqrt x * (Real.log (1 + 2 * Q / x)) ^ ((2 : ℝ) / 3) ≤
      4 + (Real.log (1 + Q)) ^ ((2 : ℝ) / 3) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hlog : |Real.log x| = -Real.log x := abs_of_nonpos (Real.log_nonpos hx.le hx1)
  have hLQ : 0 ≤ Real.log (1 + Q) := Real.log_nonneg (by linarith)
  -- Split the scale logarithm from the small reference fraction.
  have hb : Real.log (1 + 2 * Q / x) ≤ 1 + Real.log (1 + Q) + |Real.log x| := by
    have ht : 1 + 2 * Q / x ≤ (2 * (1 + Q)) / x := by
      apply (le_div_iff₀ hx).mpr
      rw [add_mul, div_mul_cancel₀ _ hx.ne']
      linarith
    have h := Real.log_le_log (show 0 < 1 + 2 * Q / x by positivity) ht
    rw [Real.log_div (by positivity : 2 * (1 + Q) ≠ 0) hx.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + Q ≠ 0)] at h
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [hlog]
    linarith only [h, htwo]
  have hL : 0 ≤ Real.log (1 + 2 * Q / x) :=
    Real.log_nonneg (by linarith [div_nonneg (show 0 ≤ 2 * Q by positivity) hx.le])
  have hp := Real.rpow_le_rpow hL hb (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hsplit := Real.rpow_add_le_add_rpow (by positivity : 0 ≤ 1 + Real.log (1 + Q))
    (abs_nonneg (Real.log x)) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hsplit' := Real.rpow_add_le_add_rpow (by norm_num : (0 : ℝ) ≤ 1) hLQ
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
  rw [Real.one_rpow] at hsplit'
  -- sqrt(x) absorbs the remaining logarithmic singularity.
  have hslog : Real.sqrt x * |Real.log x| ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, Real.log_sqrt hx.le] at h
    have hm := mul_le_mul_of_nonneg_left h hs.le
    have hi := mul_inv_cancel₀ hs.ne'
    rw [hlog]
    nlinarith only [hm, hi, hs.le]
  have hpow : |Real.log x| ^ ((2 : ℝ) / 3) ≤ 1 + |Real.log x| := by
    by_cases h : |Real.log x| ≤ 1
    · have hp' := Real.rpow_le_one (abs_nonneg (Real.log x)) h (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith [abs_nonneg (Real.log x)]
    · have hp' := Real.rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      linarith
  have hm := mul_le_mul_of_nonneg_left (le_trans hp hsplit) hs.le
  have hm' := mul_le_mul_of_nonneg_left hsplit' hs.le
  have ht := mul_le_mul_of_nonneg_left hpow hs.le
  have hq := mul_le_mul_of_nonneg_right hs1 (Real.rpow_nonneg hLQ ((2 : ℝ) / 3))
  nlinarith only [hm, hm', ht, hq, hslog, hs1]

private theorem slice_barrier_algebra (x a q Q : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (ha : 0 ≤ a) (hq : 0 < q) (hQ : 1 ≤ Q)
    (hdist : a * |q - 1| ≤ Q / x) (hsize : x ^ 2 * q ≤ x ^ 2 + Q * x) :
    x * Real.sqrt q ≤ 1 + Real.sqrt Q ∧
    x * Real.sqrt q * (Real.log (1 + a * |Real.log q|)) ^ ((2 : ℝ) / 3) ≤
      7 * (1 + Real.sqrt Q) * (1 + (Real.log (1 + Q)) ^ ((2 : ℝ) / 3)) := by
  let R := 1 + Real.sqrt Q
  let T := (Real.log (1 + Q)) ^ ((2 : ℝ) / 3)
  let L := (Real.log (1 + 2 * Q / x)) ^ ((2 : ℝ) / 3)
  have hQ0 : 0 ≤ Q := by linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith [Real.sqrt_nonneg Q]
  have hT : 0 ≤ T := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg
    (by linarith [div_nonneg (show 0 ≤ 2 * Q by positivity) hx.le])) _
  have hsx := Real.sqrt_nonneg x
  have hsq := Real.sqrt_nonneg q
  have hsQ := Real.sqrt_nonneg Q
  -- The scale condition gives a small-reference gain of sqrt(x).
  have hp : x * Real.sqrt q ≤ Real.sqrt x * R := by
    have hxsmall : x ^ 2 ≤ x := by nlinarith
    have hprod : 0 ≤ x * Real.sqrt Q := mul_nonneg hx.le hsQ
    dsimp [R]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hq.le]
    have heq : (1 + Real.sqrt Q) ^ 2 = 1 + Q + 2 * Real.sqrt Q := by
      nlinarith only [Real.sq_sqrt hQ0]
    rw [heq]
    nlinarith only [hsize, hxsmall, hprod]
  have hsx1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hpR : x * Real.sqrt q ≤ R := le_trans hp (by nlinarith)
  have hw := slice_weighted_log_div x Q hx hx1 hQ0
  change Real.sqrt x * L ≤ 4 + T at hw
  refine ⟨hpR, ?_⟩
  -- Ratios above one half retain the logarithm after the distance bound.
  by_cases hnear : (1 / 2 : ℝ) ≤ q
  · have hb : a * |Real.log q| ≤ 2 * Q / x := by
      have h := mul_le_mul_of_nonneg_left (slice_abs_log q hnear) ha
      rw [mul_div_assoc]
      nlinarith only [h, hdist]
    have hlog := Real.log_le_log (show 0 < 1 + a * |Real.log q| by positivity)
      (show 1 + a * |Real.log q| ≤ 1 + 2 * Q / x by linarith)
    have hpow := Real.rpow_le_rpow
      (Real.log_nonneg (by nlinarith [mul_nonneg ha (abs_nonneg (Real.log q))])) hlog
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg hx.le hsq)
    have hm' := mul_le_mul_of_nonneg_right hp hL
    have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ R by linarith)
    dsimp [L] at hm hm'
    change _ ≤ 7 * R * (1 + T)
    nlinarith only [hm, hm', hw', hT, hR]
  · -- Below one half, first absorb the time logarithm with sqrt(q).
    have hq1 : q ≤ 1 := by linarith
    have habs : (1 / 2 : ℝ) ≤ |q - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    have haQ : a ≤ 2 * Q / x := by
      rw [mul_div_assoc]
      nlinarith only [hdist, mul_le_mul_of_nonneg_left habs ha]
    have hl := Real.log_le_log (show 0 < 1 + a by positivity)
      (show 1 + a ≤ 1 + 2 * Q / x by linarith)
    have hlp := Real.rpow_le_rpow (Real.log_nonneg (by linarith : 1 ≤ 1 + a)) hl
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hb := brownian_slice_log_small_ratio a q ha hq hq1
    have hm := mul_le_mul_of_nonneg_left hb hx.le
    have hm' := mul_le_mul_of_nonneg_left hlp hx.le
    have hxx : x ≤ Real.sqrt x := by nlinarith [Real.sq_sqrt hx.le]
    have hm'' := mul_le_mul_of_nonneg_right hxx hL
    dsimp [L] at hm' hm''
    change _ ≤ 7 * R * (1 + T)
    nlinarith only [hm, hm', hm'', hw, hx1, hT, hR]


/-- The uniform normalized barrier estimate of
`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, using the exact logarithm
in `brownian_global_log_time_barrier`. One constant, depending only on `B`,
works for both paired reference fractions. Zero durations use the zero
extension established by `brownian_slice_barrier_zero`. -/
theorem brownian_slice_normalized_barrier (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N θ v lam : ℝ, 1 ≤ N → 0 < θ → θ < 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ N * min θ (1 - θ) →
      1 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| / (min θ (1 - θ)) ^ ((1 : ℝ) / 3) →
      1 ≤ lam → ∀ β u : ℝ, ((β, u) = (θ, v) ∨ (β, u) = (1 - θ, 1 - v)) →
      0 < u →
      β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
        (lam + B * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
          |Real.log (u / β)|)) ^ ((2 : ℝ) / 3)) ≤
      C * (1 + Real.sqrt (N ^ ((1 : ℝ) / 3) * |v - θ| /
        (min θ (1 - θ)) ^ ((1 : ℝ) / 3))) *
        (lam + 1 + (Real.log (1 + N ^ ((1 : ℝ) / 3) * |v - θ| /
          (min θ (1 - θ)) ^ ((1 : ℝ) / 3))) ^ ((2 : ℝ) / 3)) := by
  refine ⟨1 + 7 * B, by positivity, ?_⟩
  intro N θ v lam hN hθ hθ1 hv hscale hQ hlam β u hpair hu
  let η := min θ (1 - θ)
  let e := η ^ ((1 : ℝ) / 3)
  let x := β ^ ((1 : ℝ) / 3)
  let y := N ^ ((1 : ℝ) / 3)
  let d := |u - β|
  let Q := y * |v - θ| / e
  let q := u / β
  -- Both pair choices have the same displacement and η is below β.
  have hpair' : 0 < β ∧ β ≤ 1 ∧ η ≤ β ∧ d = |v - θ| := by
    rcases hpair with hp | hp
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨hθ, hθ1.le, min_le_left _ _, rfl⟩
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨by linarith, by linarith, min_le_right _ _, ?_⟩
      dsimp [d]
      have heq : (1 - v) - (1 - θ) = -(v - θ) := by ring
      rw [heq, abs_neg]
  obtain ⟨hβ, hβ1, hηβ, hdiff⟩ := hpair'
  have hη : 0 < η := lt_min hθ (by linarith)
  have he : 0 < e := Real.rpow_pos_of_pos hη _
  have hx : 0 < x := Real.rpow_pos_of_pos hβ _
  have hx1 : x ≤ 1 := Real.rpow_le_one hβ.le hβ1 (by norm_num)
  have hex : e ≤ x := Real.rpow_le_rpow hη.le hηβ (by norm_num)
  have hx3 : x ^ (3 : ℕ) = β := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  have hye : 1 ≤ y * e := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hscale
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [Real.one_rpow, Real.mul_rpow (by linarith : 0 ≤ N) hη.le] at h
  have hQ' : 1 ≤ Q := hQ
  have hQ0 : 0 ≤ Q := by linarith
  have hd : y * d = Q * e := by
    dsimp [Q]
    rw [div_mul_cancel₀ _ he.ne', hdiff]
  have ha : (N * β) ^ ((1 : ℝ) / 3) = y * x :=
    Real.mul_rpow (by linarith) hβ.le
  have hq : 0 < q := div_pos hu hβ
  have habsq : |q - 1| = d / β := by
    have heq : q - 1 = (u - β) / β := by dsimp [q]; field_simp
    rw [heq, abs_div, abs_of_pos hβ]
  -- Derive the two abstract scale bounds, without extra hypotheses.
  have hdist : (N * β) ^ ((1 : ℝ) / 3) * |q - 1| ≤ Q / x := by
    have hid : (N * β) ^ ((1 : ℝ) / 3) * |q - 1| * x ^ 2 = y * d := by
      rw [habsq, ha, ← hx3]
      field_simp
    apply (le_div_iff₀ hx).mpr
    apply (mul_le_mul_iff_left₀ hx).mp
    have hh := mul_le_mul_of_nonneg_left hex hQ0
    nlinarith only [hid, hd, hh]
  have hde : d ≤ Q * e ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hye (abs_nonneg (u - β))
    have hid : y * e * d = Q * e ^ 2 := by rw [mul_right_comm, hd]; ring
    nlinarith only [hh, hid]
  have hdx : d ≤ Q * x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left ((sq_le_sq₀ he.le hx.le).mpr hex) hQ0
    exact le_trans hde hh
  have hsize : x ^ 2 * q ≤ x ^ 2 + Q * x := by
    have hqx : q * x ^ 3 = u := by rw [hx3]; exact div_mul_cancel₀ u hβ.ne'
    have hud : u ≤ β + d := by have hh := le_abs_self (u - β); linarith only [hh]
    apply (mul_le_mul_iff_left₀ hx).mp
    nlinarith only [hqx, hx3, hud, hdx]
  obtain ⟨hp, hlog⟩ := slice_barrier_algebra x ((N * β) ^ ((1 : ℝ) / 3)) q Q
    hx hx1 (Real.rpow_nonneg (mul_nonneg (by linarith) hβ.le) _) hq hQ' hdist hsize
  -- Combine the level and logarithmic parts with the single B-dependent constant.
  let R := 1 + Real.sqrt Q
  let T := (Real.log (1 + Q)) ^ ((2 : ℝ) / 3)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hT : 0 ≤ T := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ lam by linarith)
  have hl' := mul_le_mul_of_nonneg_left hlog hB
  change x * Real.sqrt q * (lam + B *
    (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) * |Real.log q|)) ^ ((2 : ℝ) / 3)) ≤
      (1 + 7 * B) * R * (lam + 1 + T)
  change _ ≤ R * lam at hp'
  change _ ≤ B * (7 * R * (1 + T)) at hl'
  nlinarith only [hp', hl', hR, mul_nonneg hR hT, mul_nonneg hR hB,
    mul_nonneg (mul_nonneg hR hB) (show 0 ≤ lam by linarith)]


/-- The normalized estimate including zero-duration contributions, interpreted
by the continuous zero extension proved in `brownian_slice_barrier_zero`
(`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, and
`brownian_global_log_time_barrier`). The same constant works at both endpoints. -/
theorem brownian_slice_normalized_barrier_zero_extension (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N θ v lam : ℝ, 1 ≤ N → 0 < θ → θ < 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ N * min θ (1 - θ) →
      1 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| / (min θ (1 - θ)) ^ ((1 : ℝ) / 3) →
      1 ≤ lam → ∀ β u : ℝ, ((β, u) = (θ, v) ∨ (β, u) = (1 - θ, 1 - v)) →
      0 ≤ u →
      (if u = 0 then 0 else β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
        (lam + B * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
          |Real.log (u / β)|)) ^ ((2 : ℝ) / 3))) ≤
      C * (1 + Real.sqrt (N ^ ((1 : ℝ) / 3) * |v - θ| /
        (min θ (1 - θ)) ^ ((1 : ℝ) / 3))) *
        (lam + 1 + (Real.log (1 + N ^ ((1 : ℝ) / 3) * |v - θ| /
          (min θ (1 - θ)) ^ ((1 : ℝ) / 3))) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C, hC, hbound⟩ := brownian_slice_normalized_barrier B hB
  refine ⟨C, hC, ?_⟩
  intro N θ v lam hN hθ hθ1 hv hscale hQ hlam β u hpair hu
  -- At zero use the extension value; elsewhere use the positive-duration estimate.
  by_cases hz : u = 0
  · rw [ite_eq_left hz]
    have hQ0 : 0 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
        (min θ (1 - θ)) ^ ((1 : ℝ) / 3) := le_trans zero_le_one hQ
    have hL := Real.rpow_nonneg (Real.log_nonneg (show 1 ≤ 1 +
      N ^ ((1 : ℝ) / 3) * |v - θ| / (min θ (1 - θ)) ^ ((1 : ℝ) / 3) by linarith))
      ((2 : ℝ) / 3)
    positivity
  · rw [ite_eq_right hz]
    exact hbound N θ v lam hN hθ hθ1 hv hscale hQ hlam β u hpair (lt_of_le_of_ne hu (Ne.symm hz))


/-- The sum of the two normalized barrier remainders, including their continuous
zero extensions (`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`, and
`brownian_global_log_time_barrier`). The constant depends only on `B`. -/
theorem brownian_slice_normalized_barrier_sum (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N θ v lam : ℝ, 1 ≤ N → 0 < θ → θ < 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ N * min θ (1 - θ) →
      1 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| / (min θ (1 - θ)) ^ ((1 : ℝ) / 3) →
      1 ≤ lam →
      let Q := N ^ ((1 : ℝ) / 3) * |v - θ| / (min θ (1 - θ)) ^ ((1 : ℝ) / 3)
      (if v = 0 then 0 else θ ^ ((1 : ℝ) / 3) * Real.sqrt (v / θ) *
        (lam + B * (Real.log (1 + (N * θ) ^ ((1 : ℝ) / 3) *
          |Real.log (v / θ)|)) ^ ((2 : ℝ) / 3))) +
      (if 1 - v = 0 then 0 else (1 - θ) ^ ((1 : ℝ) / 3) * Real.sqrt ((1 - v) / (1 - θ)) *
        (lam + B * (Real.log (1 + (N * (1 - θ)) ^ ((1 : ℝ) / 3) *
          |Real.log ((1 - v) / (1 - θ))|)) ^ ((2 : ℝ) / 3))) ≤
      C * (1 + Real.sqrt Q) * (lam + 1 + (Real.log (1 + Q)) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C, hC, hb⟩ := brownian_slice_normalized_barrier_zero_extension B hB
  refine ⟨2 * C, by positivity, ?_⟩
  intro N θ v lam hN hθ hθ1 hv hs hQ hlam
  -- Use the same witness for the two paired contributions, then add the bounds.
  have hleft := hb N θ v lam hN hθ hθ1 hv hs hQ hlam θ v (Or.inl rfl) hv.1
  have hright := hb N θ v lam hN hθ hθ1 hv hs hQ hlam
    (1 - θ) (1 - v) (Or.inr rfl) (by linarith [hv.2])
  dsimp only
  nlinarith only [hleft, hright]

end PathLaws.DL
end
