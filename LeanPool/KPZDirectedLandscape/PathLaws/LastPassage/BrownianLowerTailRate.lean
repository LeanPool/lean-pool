/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianWrongExitRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Deterministic rates for the Brownian lower tail

Brownian tail route, Step 4: shape deficit, mixed rate intervals, the long
horizontal exit exponent, and the change to the moderate deviation scale.
All row parameters here are real; no probabilistic comparison is asserted.
-/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory Set

/-- Brownian tail route, Step 4: the shape loses at least `p²/(4n)`. -/
theorem brownian_lower_tail_shape_deficit {n p : ℝ}
    (hn : 0 < n) (hp : 0 ≤ p) (hpn : p ≤ n) :
    p + 2 * Real.sqrt (n * (n - p)) - 2 * n ≤ -(p ^ 2 / (4 * n)) := by
  set s := Real.sqrt (n * (n - p))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = n * (n - p) := Real.sq_sqrt (by positivity)
  -- Squaring gives both the endpoint bound and the arithmetic–geometric mean.
  have hsn : s ≤ n := by nlinarith only [hs2, hn, hs, mul_nonneg hn.le hp]
  have hagm : 2 * s ≤ 2 * n - p := by
    nlinarith only [hs2, sq_nonneg p, hs, hn, hpn]
  have hfactor : 0 ≤ 2 * n - p - 2 * s := by linarith only [hagm]
  have hupper : 2 * n - p + 2 * s ≤ 4 * n := by linarith only [hsn, hp]
  have hid : (2 * n - p - 2 * s) * (2 * n - p + 2 * s) = p ^ 2 := by
    nlinarith only [hs2]
  have hmul := mul_le_mul_of_nonneg_left hupper hfactor
  have hdef : p ^ 2 / (4 * n) ≤ 2 * n - p - 2 * s := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hmul, hid]
  linarith only [hdef]

private theorem characteristic_lower {n p : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hpn : p ≤ n / 4) :
    1 + (p / n) / 2 ≤ Real.sqrt (n / (n - p)) := by
  -- Normalize by q and compare the squares on the positive domain.
  let q := p / n
  have hq : 0 < q := div_pos hp hn
  have hq4 : q ≤ 1 / 4 := (div_le_iff₀ hn).2 (by linarith only [hpn])
  have hT : 0 < n - p := by linarith only [hn, hpn]
  have hq1 : 0 < 1 - q := by linarith only [hq4]
  have hratio : n / (n - p) = 1 / (1 - q) := by dsimp [q]; field_simp
  have hα2 := Real.sq_sqrt (le_of_lt (div_pos hn hT))
  have hpoly : (1 + q / 2) ^ 2 * (1 - q) = 1 - (3 * q ^ 2 + q ^ 3) / 4 := by ring
  have hsq : (1 + q / 2) ^ 2 ≤ n / (n - p) := by
    rw [hratio]
    apply (le_div_iff₀ hq1).2
    rw [hpoly]
    nlinarith only [sq_nonneg q, pow_nonneg hq.le 3]
  have hα := Real.sqrt_nonneg (n / (n - p))
  change 1 + q / 2 ≤ _
  nlinarith only [hsq, hα2, hα, hq]

/-- Brownian tail route, Step 4: the moderate regime orders all mixed rates
and reserves three quarters of the short horizontal threshold. -/
theorem brownian_lower_tail_rates {n p ε : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hpn : p ≤ n / 4) (hε : 0 < ε) (hε32 : ε ≤ 1 / 32) :
    let q := p / n
    let «λ» := ε * q
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let r := 1 - «λ»
    let α := Real.sqrt (n / (n - p))
    let ℓ := α - «λ» / 2
    let h := α + «λ» / 2
    0 < «λ» ∧ «λ» ≤ 1 / 2 ∧ 0 < r ∧ r < 1 ∧ 1 < b ∧ b < a ∧
      a ≤ ℓ ∧ ℓ < h ∧ a - b = «λ» ∧
      (a - r) * p = 3 * ε * (p ^ 2 / n) ∧
      (a - r) * p ≤ (p ^ 2 / n) / 4 := by
  dsimp only
  let q := p / n
  have hq : 0 < q := div_pos hp hn
  have hq4 : q ≤ 1 / 4 := (div_le_iff₀ hn).2 (by linarith only [hpn])
  have hlam : 0 < ε * q := mul_pos hε hq
  have hlamupper : ε * q ≤ 1 / 32 * (1 / 4) :=
    mul_le_mul hε32 hq4 hq.le (by norm_num)
  -- The characteristic lower bound and ε ≤ 1/5 order the mixed endpoints.
  have hα := characteristic_lower hn hp hpn
  have hsmall : ε * q ≤ q / 5 := by nlinarith only [mul_le_mul_of_nonneg_right hε32 hq.le, hq]
  have hend : 1 + 2 * (ε * q) ≤ Real.sqrt (n / (n - p)) - ε * q / 2 := by
    change 1 + q / 2 ≤ _ at hα
    linarith only [hα, hsmall]
  have hid : (1 + 2 * (ε * q) - (1 - ε * q)) * p = 3 * ε * (p ^ 2 / n) := by
    dsimp [q]; ring
  -- The stricter ε ≤ 1/32 also reserves the short horizontal threshold.
  have hreserve : 3 * ε * (p ^ 2 / n) ≤ (p ^ 2 / n) / 4 := by
    have := mul_le_mul_of_nonneg_right hε32 (show 0 ≤ p ^ 2 / n by positivity)
    nlinarith only [this, show 0 ≤ p ^ 2 / n by positivity]
  change 0 < ε * q ∧ _
  refine ⟨hlam, by linarith only [hlamupper], by linarith only [hlamupper],
    by linarith only [hlam], by linarith only [hlam], by linarith only [hlam],
    hend, by linarith only [hlam], by ring, hid, ?_⟩
  rw [hid]
  exact hreserve

private theorem characteristic_identities {n p : ℝ} (hn : 0 < n)
    (hT : 0 < n - p) :
    let T := n - p
    let α := Real.sqrt (n / T)
    T * α ^ 2 = n ∧ T * α = Real.sqrt (n * T) := by
  dsimp only
  have hs := Real.sq_sqrt (le_of_lt (div_pos hn hT))
  have hid : (n - p) * Real.sqrt (n / (n - p)) ^ 2 = n := by
    rw [hs]; field_simp
  refine ⟨hid, ?_⟩
  rw [Real.sqrt_mul hn.le]
  rw [Real.sqrt_div hn.le, div_eq_mul_inv]
  have hsT := Real.sq_sqrt hT.le
  have hne : Real.sqrt (n - p) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  field_simp
  nlinarith only [hsT]

/-- Brownian tail route, Step 4: the suffix cumulant has cubic error at most
`n * λ³ / 4`, with integrability on the positive mixed interval. -/
theorem brownian_lower_tail_suffix_cumulant_le {n p ε : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hpn : p ≤ n / 4) (hε : 0 < ε) (hε32 : ε ≤ 1 / 32) :
    let «λ» := ε * (p / n)
    let T := n - p
    let α := Real.sqrt (n / T)
    let ℓ := α - «λ» / 2
    let h := α + «λ» / 2
    IntervalIntegrable (fun u : ℝ => T * u + n / u) volume ℓ h ∧
    (∫ u in ℓ..h, T * u + n / u) ≤ 2 * «λ» * Real.sqrt (n * T) + n * «λ» ^ 3 / 4 := by
  dsimp only
  let «λ» := ε * (p / n)
  let T := n - p
  let α := Real.sqrt (n / T)
  let ℓ := α - «λ» / 2
  let h := α + «λ» / 2
  have hr := brownian_lower_tail_rates hn hp hpn hε hε32
  change 0 < «λ» ∧ _ at hr
  have hlam := hr.1
  have haℓ : 1 + 2 * «λ» ≤ ℓ := hr.2.2.2.2.2.2.1
  have hℓh : ℓ < h := hr.2.2.2.2.2.2.2.1
  have hℓ : 0 < ℓ := by linarith only [haℓ, hlam]
  have hh : 0 < h := lt_trans hℓ hℓh
  have hT : 0 < T := by dsimp [T]; linarith only [hn, hpn]
  have hTn : T ≤ n := by dsimp [T]; linarith only [hp]
  obtain ⟨hα2, hα⟩ := characteristic_identities hn hT
  change T * α ^ 2 = n at hα2
  change T * α = Real.sqrt (n * T) at hα
  have hi := brownian_rate_intervalIntegrable T n hℓ hh
  refine ⟨hi, ?_⟩
  -- Expand the exact excess at the characteristic rate, then bound its square.
  have hpoint (u : ℝ) (hu : u ∈ Icc ℓ h) :
      T * u + n / u ≤ 2 * Real.sqrt (n * T) + n * «λ» ^ 2 / 4 := by
    have hu1 : 1 ≤ u := by linarith only [hu.1, haℓ, hlam]
    have hu0 : 0 < u := by linarith only [hu1]
    have hdist : (u - α) ^ 2 ≤ «λ» ^ 2 / 4 := by
      dsimp [ℓ, h] at hu
      nlinarith only [mul_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hu.2)]
    have hexact : T * u + n / u - 2 * Real.sqrt (n * T) = T * (u - α) ^ 2 / u := by
      rw [← hα, ← hα2]
      field_simp
      ring
    have hnum : T * (u - α) ^ 2 ≤ n * «λ» ^ 2 / 4 := by
      calc
        _ ≤ T * («λ» ^ 2 / 4) := mul_le_mul_of_nonneg_left hdist hT.le
        _ ≤ n * («λ» ^ 2 / 4) := mul_le_mul_of_nonneg_right hTn (by positivity)
        _ = _ := by ring
    have hquot : T * (u - α) ^ 2 / u ≤ n * «λ» ^ 2 / 4 := by
      apply (div_le_iff₀ hu0).2
      exact hnum.trans (le_mul_of_one_le_right (by positivity) hu1)
    linarith only [hexact, hquot]
  -- Integrate the pointwise estimate over an interval of length λ.
  have hm := intervalIntegral.integral_mono_on hℓh.le hi
    (intervalIntegrable_const (c := 2 * Real.sqrt (n * T) + n * «λ» ^ 2 / 4)) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hlength : h - ℓ = «λ» := by dsimp [h, ℓ]; ring
  rw [hlength] at hm
  calc
    _ ≤ «λ» * (2 * Real.sqrt (n * T) + n * «λ» ^ 2 / 4) := hm
    _ = _ := by ring

/-- Brownian tail route, Step 4: the log product for the squared long-exit
probability is negative, with both oriented rate integrals integrable. -/
theorem brownian_lower_tail_long_exit_log_le {n p ε : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hpn : p ≤ n / 4) (hε : 0 < ε) (hε32 : ε ≤ 1 / 32) :
    let «λ» := ε * (p / n)
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let T := n - p
    let α := Real.sqrt (n / T)
    let ℓ := α - «λ» / 2
    let h := α + «λ» / 2
    IntervalIntegrable (fun u : ℝ => T * u + n / u) volume ℓ h ∧
    IntervalIntegrable (fun u : ℝ => n * u + n / u) volume a b ∧
    «λ» * a * p + «λ» ^ 2 * p / 2 + (∫ u in ℓ..h, T * u + n / u) +
      (∫ u in a..b, n * u + n / u) ≤ -(ε / 8) * (p ^ 3 / n ^ 2) := by
  dsimp only
  let «λ» := ε * (p / n)
  let a := 1 + 2 * «λ»
  let b := 1 + «λ»
  let T := n - p
  let α := Real.sqrt (n / T)
  let ℓ := α - «λ» / 2
  let h := α + «λ» / 2
  have hlam : 0 < «λ» := mul_pos hε (div_pos hp hn)
  have ha : 0 < a := by dsimp [a]; linarith only [hlam]
  have hb : 0 < b := by dsimp [b]; linarith only [hlam]
  have hba : b ≤ a := by dsimp [a, b]; linarith only [hlam]
  obtain ⟨hi, hsuffix⟩ := brownian_lower_tail_suffix_cumulant_le hn hp hpn hε hε32
  have hj := brownian_rate_intervalIntegrable n n ha hb
  refine ⟨hi, hj, ?_⟩
  -- The reversed stationary integral is at most -2nλ by the exact excess.
  have hstationary : (∫ u in a..b, n * u + n / u) ≤ -2 * n * «λ» := by
    have hpoint (u : ℝ) (hu : u ∈ Icc b a) : 2 * n ≤ n * u + n / u := by
      have hu0 : 0 < u := lt_of_lt_of_le hb hu.1
      have hexact : n * u + n / u - 2 * n = n * (u - 1) ^ 2 / u := by
        field_simp
        ring
      have hpos : 0 ≤ n * (u - 1) ^ 2 / u := by positivity
      linarith only [hexact, hpos]
    have hm := intervalIntegral.integral_mono_on hba
      (intervalIntegrable_const (c := 2 * n)) hj.symm hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    rw [intervalIntegral.integral_symm b a]
    have hlength : a - b = «λ» := by dsimp [a, b]; ring
    rw [hlength] at hm
    nlinarith only [hm]
  -- Reserve the quadratic shape deficit, then collect the cubic correction.
  have hshape := brownian_lower_tail_shape_deficit hn hp.le
    (show p ≤ n by linarith only [hn, hpn])
  have hscaled := mul_le_mul_of_nonneg_left hshape hlam.le
  have halgebra :
      «λ» * (a - 1) * p + «λ» ^ 2 * p / 2 + n * «λ» ^ 3 / 4 -
        «λ» * p ^ 2 / (4 * n) =
      (-(ε / 4) + (5 / 2 : ℝ) * ε ^ 2 + ε ^ 3 / 4) * (p ^ 3 / n ^ 2) := by
    dsimp [a, «λ»]
    field_simp
    ring
  have hpre : «λ» * a * p + «λ» ^ 2 * p / 2 +
      (∫ u in ℓ..h, T * u + n / u) + (∫ u in a..b, n * u + n / u) ≤
      «λ» * (a - 1) * p + «λ» ^ 2 * p / 2 + n * «λ» ^ 3 / 4 -
        «λ» * p ^ 2 / (4 * n) := by
    change (∫ u in ℓ..h, T * u + n / u) ≤
      2 * «λ» * Real.sqrt (n * T) + n * «λ» ^ 3 / 4 at hsuffix
    change «λ» * (p + 2 * Real.sqrt (n * T) - 2 * n) ≤ _ at hscaled
    calc
      _ ≤ «λ» * a * p + «λ» ^ 2 * p / 2 +
          (2 * «λ» * Real.sqrt (n * T) + n * «λ» ^ 3 / 4) + (-2 * n * «λ») :=
        add_le_add (add_le_add le_rfl hsuffix) hstationary
      _ = («λ» * (a - 1) * p + «λ» ^ 2 * p / 2 + n * «λ» ^ 3 / 4) +
          «λ» * (p + 2 * Real.sqrt (n * T) - 2 * n) := by ring
      _ ≤ («λ» * (a - 1) * p + «λ» ^ 2 * p / 2 + n * «λ» ^ 3 / 4) +
          «λ» * (-(p ^ 2 / (4 * n))) := add_le_add le_rfl hscaled
      _ = _ := by ring
  -- The two positive corrections use at most half of the negative coefficient.
  have hεsq : ε ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hε.le hε32 2
  have hsmall : (5 / 2 : ℝ) * ε + ε ^ 2 / 4 ≤ 1 / 8 := by
    nlinarith only [hε32, hεsq]
  have hcoef : -(ε / 4) + (5 / 2 : ℝ) * ε ^ 2 + ε ^ 3 / 4 ≤ -(ε / 8) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hε.le]
  calc
    _ ≤ _ := hpre
    _ = _ := halgebra
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Brownian tail route, Step 4: the moderate deviation scale turns all
three deterministic exponents into `m^(3/2)`. -/
theorem brownian_lower_tail_scale_identities {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    let x := m * n ^ ((1 : ℝ) / 3)
    let p := Real.sqrt m * n ^ ((2 : ℝ) / 3)
    0 < p ∧ x = p ^ 2 / n ∧ p ^ 3 / n ^ 2 = m ^ ((3 : ℝ) / 2) ∧
      p ^ 3 / n ^ 2 = x ^ 2 / p := by
  dsimp only
  let c := n ^ ((1 : ℝ) / 3)
  let s := Real.sqrt m
  have hc : 0 < c := Real.rpow_pos_of_pos hn _
  have hs : 0 < s := Real.sqrt_pos.2 hm
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm.le
  -- Normalize the powers of n to the positive cube root.
  have hc3 : c ^ 3 = n := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hc2 : n ^ ((2 : ℝ) / 3) = c ^ 2 := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hs3 : s ^ 3 = m ^ ((3 : ℝ) / 2) := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm.le]
    norm_num
  rw [hc2]
  change 0 < s * c ^ 2 ∧ m * c = (s * c ^ 2) ^ 2 / n ∧
    (s * c ^ 2) ^ 3 / n ^ 2 = m ^ ((3 : ℝ) / 2) ∧
    (s * c ^ 2) ^ 3 / n ^ 2 = (m * c) ^ 2 / (s * c ^ 2)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [← hc3, ← hs2]
    field_simp
  · rw [← hc3, ← hs3]
    field_simp
  · rw [← hc3, ← hs2]
    field_simp

/-- Brownian tail route, Step 4: the negative-tilt threshold on the moderate
scale has exponent `(ε/2) * m^(3/2)`. -/
theorem brownian_lower_tail_tilt_scale {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (ε : ℝ) :
    let x := m * n ^ ((1 : ℝ) / 3)
    let p := Real.sqrt m * n ^ ((2 : ℝ) / 3)
    let «λ» := ε * p / n
    «λ» * x / 2 = (ε / 2) * m ^ ((3 : ℝ) / 2) := by
  dsimp only
  obtain ⟨_, hx, hp3, _⟩ := brownian_lower_tail_scale_identities hm hn
  rw [hx, ← hp3]
  ring

/-- Brownian tail route, Step 4: choosing `ε = 1/32` gives the explicit
long-exit exponent `-m^(3/2)/256` in the moderate regime. -/
theorem brownian_lower_tail_long_exit_scale_le {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hpn : Real.sqrt m * n ^ ((2 : ℝ) / 3) ≤ n / 4) :
    let p := Real.sqrt m * n ^ ((2 : ℝ) / 3)
    let «λ» := (1 / 32 : ℝ) * (p / n)
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let T := n - p
    let α := Real.sqrt (n / T)
    let ℓ := α - «λ» / 2
    let h := α + «λ» / 2
    IntervalIntegrable (fun u : ℝ => T * u + n / u) volume ℓ h ∧
    IntervalIntegrable (fun u : ℝ => n * u + n / u) volume a b ∧
    «λ» * a * p + «λ» ^ 2 * p / 2 + (∫ u in ℓ..h, T * u + n / u) +
      (∫ u in a..b, n * u + n / u) ≤ -(1 / 256 : ℝ) * m ^ ((3 : ℝ) / 2) := by
  dsimp only
  obtain ⟨hp, _, hp3, _⟩ := brownian_lower_tail_scale_identities hm hn
  obtain ⟨hi, hj, hlog⟩ := brownian_lower_tail_long_exit_log_le hn hp hpn
    (show (0 : ℝ) < 1 / 32 by norm_num) (le_refl _)
  refine ⟨hi, hj, ?_⟩
  rw [hp3] at hlog
  norm_num only [div_div, one_mul] at hlog
  exact hlog

end PathLaws.LastPassage
