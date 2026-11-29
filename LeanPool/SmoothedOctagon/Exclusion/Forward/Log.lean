/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Forward.Edge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Case F: logarithm bounds and the function `f`

## Main API

* `ff_log_atanh`: `log v = log((1 + τ)/(1 - τ))` with `τ = (v - 1)/(v + 1)`.
* `ff_log_ge_sum`, `ff_log_le_sum`: the truncated series
  `∑_{k<n} 2τ^{2k+1}/(2k+1) ≤ log((1+τ)/(1-τ)) ≤ ∑_{k<n} 2τ^{2k+1}/(2k+1) +
    2τ^{2n+1}/((2n+1)(1-τ²))`
  for `0 ≤ τ < 1`.
* `ff_log_ge_two`: `log v ≥ 2(v - 1)/(v + 1)` for `v ≥ 1`; `ff_log_ge_three`:
  `log v ≥ 2τ + 2τ³/3`; `ff_log_le_three`: `log v ≤ 2τ + 2τ³/(3(1 - τ²))`.
* `ff_log_five_fourths_lt`: `log(5/4) < 9/40`.
* `ff_f_nonneg` (`f(r) ≥ 0` for `r ≥ 1`), `ff_f_le_cube` (`f(1 + t) ≤ t³/6`).
-/

@[expose] public section

namespace SmoothedOctagon

open Real Finset

/-- The atanh series for `0 ≤ τ < 1`. -/
theorem ff_hasSum_log {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    HasSum (fun k : ℕ ↦ 2 * (1 / (2 * k + 1)) * τ ^ (2 * k + 1)) (Real.log ((1 + τ) / (1
      - τ))) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := τ) (by rw [abs_of_nonneg h0]; exact h1)
  rwa [← Real.log_div (by linarith) (by linarith)] at h

theorem ff_log_ge_sum {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) (n : ℕ) :
    ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * τ ^ (2 * k + 1) ≤ Real.log ((1 + τ) / (1 - τ)) :=
  sum_le_hasSum (range n) (fun k _ ↦ by positivity) (ff_hasSum_log h0 h1)

theorem ff_log_le_sum {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) (n : ℕ) :
    Real.log ((1 + τ) / (1 - τ)) ≤ ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * τ ^ (2 * k + 1) +
      2 * τ ^ (2 * n + 1) / ((2 * n + 1) * (1 - τ ^ 2)) := by
  have hs := ff_hasSum_log h0 h1
  have ht := (hasSum_nat_add_iff' n).2 hs
  have hτ2 : τ ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ ↦ 2 * τ ^ (2 * n + 1) / (2 * n + 1) * (τ ^ 2) ^ k)
      (2 * τ ^ (2 * n + 1) / (2 * n + 1) * (1 - τ ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hτ2).mul_left _
  have hle := hasSum_le (fun k ↦ ?_) ht hg
  · have e : 2 * τ ^ (2 * n + 1) / (2 * n + 1) * (1 - τ ^ 2)⁻¹ =
        2 * τ ^ (2 * n + 1) / ((2 * n + 1) * (1 - τ ^ 2)) := by
      field_simp
    rw [e] at hle
    linarith
  · have e : τ ^ (2 * (k + n) + 1) = τ ^ (2 * n + 1) * (τ ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e]
    have hk : (2 * (n : ℝ) + 1) ≤ 2 * ((k + n : ℕ) : ℝ) + 1 := by
      push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have hp : 0 ≤ τ ^ (2 * n + 1) * (τ ^ 2) ^ k := by positivity
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have : 2 * (τ ^ (2 * n + 1) * (τ ^ 2) ^ k) / (2 * ((k + n : ℕ) : ℝ) + 1) ≤
        2 * (τ ^ (2 * n + 1) * (τ ^ 2) ^ k) / (2 * n + 1) :=
      div_le_div_of_nonneg_left (by positivity) hpos hk
    calc _ = 2 * (τ ^ (2 * n + 1) * (τ ^ 2) ^ k) / (2 * ((k + n : ℕ) : ℝ) + 1) := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- `log v = log((1 + τ)/(1 - τ))`, `τ = (v - 1)/(v + 1)`. -/
theorem ff_log_atanh {v : ℝ} (hv : 0 < v) :
    Real.log v = Real.log ((1 + (v - 1) / (v + 1)) / (1 - (v - 1) / (v + 1))) := by
  congr 1; field_simp; ring

theorem ff_tau_bounds {v : ℝ} (hv : 1 ≤ v) : 0 ≤ (v - 1) / (v + 1) ∧ (v - 1) / (v + 1) < 1 := by
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- `log v ≥ 2(v - 1)/(v + 1)` for `v ≥ 1`. -/
theorem ff_log_ge_two {v : ℝ} (hv : 1 ≤ v) : 2 * ((v - 1) / (v + 1)) ≤ Real.log v := by
  obtain ⟨h0, h1⟩ := ff_tau_bounds hv
  have := ff_log_ge_sum h0 h1 1
  rw [ff_log_atanh (by linarith : (0 : ℝ) < v)]
  simpa using this

/-- `log v ≥ 2τ + 2τ³/3` for `v ≥ 1`. -/
theorem ff_log_ge_three {v : ℝ} (hv : 1 ≤ v) :
    2 * ((v - 1) / (v + 1)) + 2 * ((v - 1) / (v + 1)) ^ 3 / 3 ≤ Real.log v := by
  obtain ⟨h0, h1⟩ := ff_tau_bounds hv
  have := ff_log_ge_sum h0 h1 2
  rw [ff_log_atanh (by linarith : (0 : ℝ) < v)]
  simp only [sum_range_succ, sum_range_zero] at this
  norm_num at this
  linarith

/-- `log v ≤ 2τ + 2τ³/(3(1 - τ²))` for `v ≥ 1`. -/
theorem ff_log_le_three {v : ℝ} (hv : 1 ≤ v) :
    Real.log v ≤ 2 * ((v - 1) / (v + 1)) +
      2 * ((v - 1) / (v + 1)) ^ 3 / (3 * (1 - ((v - 1) / (v + 1)) ^ 2)) := by
  obtain ⟨h0, h1⟩ := ff_tau_bounds hv
  have := ff_log_le_sum h0 h1 1
  rw [ff_log_atanh (by linarith : (0 : ℝ) < v)]
  simp only [sum_range_succ, sum_range_zero] at this
  norm_num at this
  linarith

/-- `log(5/4) < 9/40`. -/
theorem ff_log_five_fourths_lt : Real.log (5 / 4) < 9 / 40 := by
  have := ff_log_le_three (v := 5 / 4) (by norm_num)
  norm_num at this
  linarith

/-- `f(r) = (r - r⁻¹)/2 - log r ≥ 0` for `r ≥ 1`. -/
theorem ff_f_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ ffLogGap r := by
  have hy : 0 ≤ Real.log r := Real.log_nonneg hr
  have h := Real.self_le_sinh_iff.2 hy
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith)] at h
  unfold ffLogGap; linarith

/-- `f(1 + t) ≤ t³/6` for `t ≥ 0`: the difference vanishes at `0` and has derivative
`t²/2 - t²/(2(1 + t)²) ≥ 0`. -/
theorem ff_f_le_cube {t : ℝ} (ht : 0 ≤ t) : ffLogGap (1 + t) ≤ t ^ 3 / 6 := by
  have key := ff_le_of_deriv (f := fun s ↦ s ^ 3 / 6 - ffLogGap (1 + s))
    (f' := fun s ↦ s ^ 2 / 2 - s ^ 2 / (2 * (1 + s) ^ 2)) ht (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have : ffLogGap (1 + 0) = 0 := by simp [ffLogGap]
    rw [this] at key
    linarith
  · have hs0 : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log hs0.ne'
    have hc : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have h2 := hc.inv hs0.ne'
    have h := (((hasDerivAt_pow 3 s).div_const 6).sub
      (((hc.sub h2).div_const 2).sub h1))
    convert h using 1
    · ext y; simp [ffLogGap]
    · field_simp; ring
  · have hs0 : 0 < 1 + s := by linarith [hs.1]
    have : s ^ 2 / (2 * (1 + s) ^ 2) ≤ s ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num)
      nlinarith [hs.1]
    linarith

/-- The hyperbolic-sine upper bound for the logarithm. -/
theorem ff_log_lt_sqrt_quotient {v : ℝ} (hv : 1 < v) :
    Real.log v < (v - 1) / √v := by
  have hv0 : 0 < v := by linarith
  have hr : 0 < √v := Real.sqrt_pos.2 hv0
  have hr1 : 1 < √v := by rw [Real.lt_sqrt (by norm_num)]; simpa using hv
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos hr1)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hr] at h
  rw [Real.log_sqrt hv0.le] at h
  have e : √v - (√v)⁻¹ = (v - 1) / √v := by
    field_simp
    nlinarith only [Real.sq_sqrt hv0.le]
  rw [← e]
  linarith only [h]

/-- Strict midpoint lower bound for the reciprocal integral. -/
theorem ff_log_gt_midpoint {v : ℝ} (hv : 1 < v) :
    2 * (v - 1) / (v + 1) < Real.log v := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) v,
      HasDerivAt (fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1))
        ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < t + 1 := by linarith
    have h := (hasDerivAt_log ht0.ne').sub
      ((((hasDerivAt_id t).sub_const 1).const_mul 2).div
        ((hasDerivAt_id t).add_const 1) ht1.ne')
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hm : StrictMonoOn (fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1)) (Set.Icc 1 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
      have ht0 : 0 < t := by linarith [ht.1]
      exact div_pos (sq_pos_of_pos (by linarith [ht.1] : 0 < t - 1)) (by positivity)
  have h := hm ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv
  norm_num at h
  linarith only [h]

/-- The floor increases in the factor: `F_x(r) ≤ F_x(r')` for `1/2 ≤ x`, `1 < r ≤ r'`. -/
theorem ff_F_mono {x r r' : ℝ} (hx : 1 / 2 ≤ x) (hr : 1 < r) (hrr : r ≤ r') :
    ffFloor x r ≤ ffFloor x r' := by
  refine ff_le_of_deriv (f := ffFloor x)
    (f' := fun s ↦ x ^ 2 - x * ((s - 1 - Real.log s) / (s - 1) ^ 2)) hrr (fun s hs ↦ ?_)
    (fun s hs ↦ ?_)
  · have hs1 : 1 < s := lt_of_lt_of_le hr hs.1
    have hl := Real.hasDerivAt_log (by linarith : s ≠ 0)
    have h := (((hasDerivAt_id s).const_mul (x ^ 2)).const_add 1).sub
      ((((hasDerivAt_id s).mul hl).const_mul x).div ((hasDerivAt_id s).sub_const 1)
        (by simp; linarith))
    convert h using 1
    · ext y; simp only [ffFloor, id, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]; ring
    · have : s - 1 ≠ 0 := by linarith
      simp only [id, Pi.mul_apply]
      field_simp
      ring
  · have hs1 : 1 < s := lt_of_lt_of_le hr hs.1
    have hlog := ff_log_ge_two hs1.le
    have hs0 : 0 < s + 1 := by linarith
    have e : 2 * ((s - 1) / (s + 1)) = 2 * (s - 1) / (s + 1) := by ring
    rw [e, div_le_iff₀ hs0] at hlog
    have hb : s - 1 - Real.log s ≤ (s - 1) ^ 2 / 2 := by nlinarith
    have hq : (s - 1 - Real.log s) / (s - 1) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hx0 : 0 ≤ x := by linarith
    nlinarith

/-- Simpson's upper bound for the reciprocal integral from `1` to `q`. -/
noncomputable def ffLogSimpson (q : ℝ) : ℝ :=
  (q - 1) * (q ^ 2 + 10 * q + 1) / (6 * q * (q + 1))

theorem ff_log_le_simpson {q : ℝ} (hq : 1 ≤ q) : log q ≤ ffLogSimpson q := by
  have hh := ff_le_of_deriv
    (f := fun z => ffLogSimpson z - log z)
    (f' := fun z => (z - 1) ^ 4 / (6 * z ^ 2 * (z + 1) ^ 2)) hq
    (fun z hz => ?_) (fun z hz => by positivity)
  · norm_num [ffLogSimpson] at hh
    simpa only [ffLogSimpson] using hh
  · have hz0 : 0 < z := by linarith only [hz.1]
    have hn := ((hasDerivAt_id z).sub_const 1).mul
      (((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul (10 : ℝ))).add_const 1)
    have hd := ((hasDerivAt_id z).const_mul (6 : ℝ)).mul ((hasDerivAt_id z).add_const 1)
    have h := (hn.div hd (by dsimp; positivity)).sub (hasDerivAt_log hz0.ne')
    refine h.congr_deriv ?_
    norm_num
    field_simp
    ring


/-- The same Simpson bound in displacement coordinates, with positive denominators. -/
theorem ff_log_one_add_le_simpson {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t / 6 * (1 + 8 / (2 + t) + 1 / (1 + t)) := by
  have h1 : 1 + t ≠ 0 := by linarith only [ht]
  have h2 : 2 + t ≠ 0 := by linarith only [ht]
  have h := ff_log_le_simpson (q := 1 + t) (by linarith only [ht])
  have he : ffLogSimpson (1 + t) = t / 6 * (1 + 8 / (2 + t) + 1 / (1 + t)) := by
    unfold ffLogSimpson
    field_simp [h1, h2]
    ring
  rwa [he] at h

end SmoothedOctagon
