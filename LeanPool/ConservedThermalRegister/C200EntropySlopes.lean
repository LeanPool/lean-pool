/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # C200: entropy slopes on countably supported signed terminal laws -/

@[expose] public section

namespace C200.Coding.EntropySlopes
open Set Real Filter

/-- A uniformly summable majorant for differentiated power moments, valid even at zero atoms. -/
theorem score_majorant {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : s ≤ 1 / 4) :
    c * Real.exp (s * (-Real.log c)) * (-Real.log c) ≤ 4 * Real.sqrt c := by
  rcases hc.eq_or_lt with h|h
  · simp [←h]
  let u := -Real.log c
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hc hc1)
  have hb : u ≤ 4 * Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have he : Real.exp (s * u) ≤ Real.exp (u / 4) := Real.exp_le_exp.mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hu])
  have hsqrt : c * Real.exp (u / 4) * Real.exp (u / 4) = Real.sqrt c := by
    rw [mul_assoc, ←Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h, ← Real.exp_log h,
      ←Real.exp_add]
    congr 1
    dsimp [u]
    rw [Real.log_exp]
    ring
  change c * Real.exp (s * u) * u ≤ _
  calc c * Real.exp (s * u) * u ≤ c * Real.exp (u / 4) * (4 * Real.exp (u / 4)) :=
         mul_le_mul (mul_le_mul_of_nonneg_left he hc) hb hu (by positivity)
       _ = 4 * Real.sqrt c := by rw [←hsqrt]; ring

/-- Weighted exponential tilt; atoms of mass zero contribute zero for all parameters. -/
noncomputable def tilt {ι : Type*} (m c : ι → ℝ) (s : ℝ) : ℝ :=
  ∑' i, m i * c i * Real.exp (s * (-Real.log (c i)))

/-- Exact countable Shannon slope of a log power moment at exponent one, also for the
conditional tilt by choosing the first weight to be the carry terminal marginal. -/
theorem log_tilt_deriv {ι : Type*} (m c : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hc : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1)
    (hnorm : HasSum (fun i => m i * c i) 1)
    (hsumm : Summable (fun i => m i * Real.sqrt (c i))) :
    HasDerivAt (fun s => Real.log (tilt m c s))
      (∑' i, m i * c i * (-Real.log (c i))) 0 := by
  let g (i : ι) (s : ℝ) := m i * c i * Real.exp (s * (-Real.log (c i)))
  let g' (i : ι) (s : ℝ) := g i s * (-Real.log (c i))
  have d (i : ι) (s : ℝ) : HasDerivAt (g i) (g' i s) s := by
    simpa [g, g', mul_assoc] using ((((hasDerivAt_id s).mul_const (-Real.log (c
      i))).exp).const_mul (m i * c i))
  have b (i : ι) (s : ℝ) (hs : s ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
      ‖g' i s‖ ≤ 4 * (m i * Real.sqrt (c i)) := by
    have hu := Real.log_nonpos (hc i) (h1 i)
    have hnn : 0 ≤ g' i s := mul_nonneg (mul_nonneg (mul_nonneg (hm i) (hc i)) (Real.exp_nonneg
      _)) (neg_nonneg.mpr hu)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact calc
      g' i s = m i * (c i * Real.exp (s * (-Real.log (c i))) * (-Real.log (c i))) := by
        dsimp [g', g]; ring
      _ ≤ m i * (4 * Real.sqrt (c i)) := mul_le_mul_of_nonneg_left (score_majorant (hc i) (h1 i)
        hs.2.le) (hm i)
      _ = _ := by ring
  have h0 : (0 : ℝ) ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by constructor <;> norm_num
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (hsumm.mul_left 4)
    isOpen_Ioo isPreconnected_Ioo (fun i s _ => d i s) b h0 (by simpa [g] using hnorm.summable) h0
  have v : tilt m c 0 = 1 := by simpa [tilt] using hnorm.tsum_eq
  have hD : HasDerivAt (tilt m c) (∑' i, m i * c i * (-Real.log (c i))) 0 := by
    change HasDerivAt (fun s => ∑' i, g i s) _ 0
    convert hd using 1
    exact tsum_congr (fun i => by simp only [g', g, zero_mul, Real.exp_zero, mul_one])
  simpa [v] using hD.log (by rw [v]; norm_num)

/-- On the positive-exponent interval this tilt is exactly the power moment, including
zero-probability atoms (the signed entropy convention has no effect there). -/
theorem tilt_eq_power {ι : Type*} (m c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) {s : ℝ} (hs : s < 1) :
    tilt m c s = ∑' i, m i * (c i) ^ (1 - s) := by
  apply tsum_congr; intro i
  rcases (hc i).eq_or_lt with e|e
  · simp [←e, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hs))]
  · rw [Real.rpow_def_of_pos e, show Real.log (c i) * (1 - s) = Real.log (c i) + s * (-Real.log (c
    i)) by ring,
        Real.exp_add, Real.exp_log e, mul_assoc]

/-- A strict entropy slack yields a *positive interval* of exponentially favorable
moment parameters, not just a formal statement about a derivative at zero. -/
theorem log_upper_eventually {ι : Type*} (m c : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hc : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hmass : HasSum (fun i => m i * c i) 1)
    (hhalf : Summable (fun i => m i * Real.sqrt (c i))) {B : ℝ}
    (hB : (∑' i, m i * c i * (-Real.log (c i))) < B) :
    ∀ᶠ s in nhdsWithin 0 (Ioi 0), Real.log (tilt m c s) < s * B := by
  have der := (log_tilt_deriv m c hm hc hc1 hmass hhalf).tendsto_slope_zero_right
  have h0 : tilt m c 0 = 1 := by simpa [tilt] using hmass.tsum_eq
  filter_upwards [der.eventually_lt_const hB, self_mem_nhdsWithin] with s hs hsp
  simp only [zero_add, h0, Real.log_one, sub_zero, smul_eq_mul] at hs
  have sp : 0 < s := hsp
  rwa [←div_eq_inv_mul, div_lt_iff₀ sp, mul_comm B s] at hs

/-- The right-hand power moment (order above one) has a strict exponential
gain for every entropy lower threshold below the terminal-conditioned entropy. -/
theorem log_lower_eventually {ι : Type*} (m c : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hc : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hmass : HasSum (fun i => m i * c i) 1)
    (hhalf : Summable (fun i => m i * Real.sqrt (c i))) {B : ℝ}
    (hB : B < ∑' i, m i * c i * (-Real.log (c i))) :
    ∀ᶠ s in nhdsWithin 0 (Ioi 0), Real.log (tilt m c (-s)) < -s * B := by
  let H := ∑' i, m i * c i * (-Real.log (c i))
  have hD := log_tilt_deriv m c hm hc hc1 hmass hhalf
  have hN : HasDerivAt (fun s => Real.log (tilt m c (-s))) (-H) 0 := by
    have d' : HasDerivAt (fun s => Real.log (tilt m c s)) H (-(0 : ℝ)) := by simpa [H] using hD
    simpa [Function.comp_def] using d'.comp (h := fun x : ℝ => -x) (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have der := hN.tendsto_slope_zero_right
  have h0 : tilt m c 0 = 1 := by simpa [tilt] using hmass.tsum_eq
  filter_upwards [der.eventually_lt_const (neg_lt_neg hB), self_mem_nhdsWithin] with s hs hsp
  simp only [zero_add, neg_zero, h0, Real.log_one, sub_zero, smul_eq_mul] at hs
  have sp : 0 < s := hsp
  rw [←div_eq_inv_mul, div_lt_iff₀ sp] at hs
  linarith

end C200.Coding.EntropySlopes
