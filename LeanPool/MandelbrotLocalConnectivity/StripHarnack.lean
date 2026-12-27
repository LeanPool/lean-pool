/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Real.Pi.Bounds
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-! # Lemma 3.4 of the satellite paper [Jas26b]: the analytic core

`g` is holomorphic near a vertical strip, `Re g > 0` inside, `Re g = 0` on the imaginary axis, and
`g(s + iT) = g(s) + 2πi`. On the axis, `Re g'` equals `2π/T` up to a factor `exp(± 2T/x₀)`.
Here `2x₀` is at most the width of the strip. With periods `2π` and `4π` this bounds the
derivative of the
circle map by `2 exp(12π/x₀)`. The width is `2π²/L`, which gives `log|A'| ≤ C(1+L)`.

The geometric input (that the loop of length `L` produces such `g`, `g₁`) is NOT formalized here. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate Interval

namespace MLC.Harnack

/-- Schwarz lemma for the right half-plane. -/
lemma norm_deriv_le {g : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball z R)) (hpos : ∀ w ∈ ball z R, 0 < (g w).re) :
    ‖deriv g z‖ ≤ 2 * (g z).re / R :=
  by
  have hz : z ∈ ball z R := mem_ball_self hR
  set a := g z
  have ha : 0 < a.re := hpos z hz
  have hden : ∀ w ∈ ball z R, g w + conj a ≠ 0 := fun w hw h => by
    have := congrArg Complex.re h; simp at this; linarith [hpos w hw]
  let k : ℂ → ℂ := fun w => (g w - a) / (g w + conj a)
  have hk : DifferentiableOn ℂ k (ball z R) := (hd.sub_const a).div (hd.add_const _) hden
  have hkz : k z = 0 := by simp [k, a]
  have hmaps : MapsTo k (ball z R) (ball (k z) 1) :=
    by
    intro w hw
    rw [hkz, mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 (hden w hw))]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    nlinarith [mul_pos (hpos w hw) ha]
  have h1 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball hk (hmaps.mono_right ball_subset_closedBall) hR
  have hgd : HasDerivAt g (deriv g z) z :=
    (hd.differentiableAt (ball_mem_nhds z hR)).hasDerivAt
  have hkd : deriv k z = deriv g z / (2 * a.re : ℝ) :=
    by
    have h2 := ((hgd.sub_const a).div (hgd.add_const (conj a)) (hden z hz)).deriv
    have h3 : g z + conj a = ((2 * a.re : ℝ) : ℂ) := by change a + conj a = _; rw [add_conj]
    have h4 : ((2 * a.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * a.re) ≠ 0)
    change deriv k z = _
    rw [show k = (fun x => g x - a) / fun x => g x + conj a from rfl, h2, h3]
    change (deriv g z * _ - (a - a) * deriv g z) / _ = _
    field_simp
    ring
  rw [hkd, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h1
  calc
    _ ≤ _ := h1
    _ = _ := by ring

variable {g : ℂ → ℂ} {x₀ ε T : ℝ}

/-- The hypotheses on `g`. -/
structure Lift (g : ℂ → ℂ) (x₀ ε T : ℝ) : Prop where
  x₀_pos : 0 < x₀
  ε_pos : 0 < ε
  T_pos : 0 < T
  diff : DifferentiableOn ℂ g {s | -ε < s.re ∧ s.re < 2 * x₀}
  re_pos : ∀ s : ℂ, 0 < s.re → s.re < 2 * x₀ → 0 < (g s).re
  re_zero : ∀ s : ℂ, s.re = 0 → (g s).re = 0
  period : ∀ s : ℂ, -ε < s.re → s.re < 2 * x₀ → g (s + T * I) = g s + 2 * π * I

namespace Lift
variable (H : Lift g x₀ ε T)
include H

omit H in
lemma isOpen_dom : IsOpen {s : ℂ | -ε < s.re ∧ s.re < 2 * x₀} :=
  isOpen_Ioo.preimage continuous_re

lemma diffAt {s : ℂ} (h1 : -ε < s.re) (h2 : s.re < 2 * x₀) : DifferentiableAt ℂ g s :=
  H.diff.differentiableAt (isOpen_dom.mem_nhds ⟨h1, h2⟩)

/-- Harnack along the line `Re s = x₀`. -/
lemma harnack (y y' : ℝ) :
    (g (x₀ + y * I)).re ≤ Real.exp (2 / x₀ * |y - y'|) * (g (x₀ + y' * I)).re := by
  have hx := H.x₀_pos
  have hε := H.ε_pos
  let u : ℝ → ℝ := fun t => (g (x₀ + t * I)).re
  have hu : ∀ t, 0 < u t := fun t => H.re_pos _ (by simpa) (by simp; linarith)
  have hball : ∀ t : ℝ, ball (x₀ + t * I : ℂ) x₀ ⊆ {s | 0 < s.re ∧ s.re < 2 * x₀} := by
    intro t w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := (abs_le.1 (abs_re_le_norm (w - (x₀ + t * I))))
    simp at this
    constructor <;> linarith
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.log (u t))
      ((deriv g (x₀ + t * I) * I).re / u t) t := by
    intro t
    have h1 := (H.diffAt (s := x₀ + t * I) (by simp; linarith) (by simp; linarith)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (x₀ : ℂ) + z * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x₀ : ℂ)
    have h3 : HasDerivAt u (deriv g (x₀ + t * I) * I).re t :=
      (HasDerivAt.comp (t : ℂ) h1 h2).real_of_complex
    exact h3.log (hu t).ne'
  have hbd : ∀ t : ℝ, ‖(deriv g (x₀ + t * I) * I).re / u t‖ ≤ 2 / x₀ := by
    intro t
    have h1 := norm_deriv_le hx (z := x₀ + t * I)
      (H.diff.mono fun w hw => ⟨by linarith [(hball t hw).1], (hball t hw).2⟩)
      fun w hw => H.re_pos w (hball t hw).1 (hball t hw).2
    rw [norm_div, Real.norm_of_nonneg (hu t).le, div_le_iff₀ (hu t)]
    calc |(deriv g (x₀ + t * I) * I).re| ≤ ‖deriv g (x₀ + t * I) * I‖ := abs_re_le_norm _
      _ = ‖deriv g (x₀ + t * I)‖ := by simp
      _ ≤ _ := h1
      _ = _ := by simp only [u]; ring
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := y') (y := y)
    (fun t _ => (hder t).hasDerivWithinAt) (fun t _ => hbd t) (mem_univ _) (mem_univ _)
  have h1 := (le_abs_self _).trans hlip
  rw [Real.norm_eq_abs] at h1
  have h2 : u y = Real.exp (Real.log (u y) - Real.log (u y')) * u y' := by
    rw [Real.exp_sub, Real.exp_log (hu y), Real.exp_log (hu y')]
    field_simp [(hu y').ne']
  change u y ≤ _ * u y'
  rw [h2]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (hu y').le

/-- The mean of `Re g` over a period of the line `Re s = x₀`. -/
lemma mean (y : ℝ) : ∫ t in y..(y + T), (g (x₀ + t * I)).re = 2 * π * x₀ := by
  have hx := H.x₀_pos
  have hε := H.ε_pos
  have hsub : ([[(0 : ℝ), x₀]] ×ℂ [[y, y + T]]) ⊆ {s | -ε < s.re ∧ s.re < 2 * x₀} := by
    intro s hs
    have := hs.1
    rw [mem_preimage, uIcc_of_le hx.le] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (y * I) (x₀ + (y + T : ℝ)
      * I)
    (by simpa using H.diff.mono hsub)
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_re,
      add_zero,
    mul_im, zero_add, add_im] at h
  have hcont : ∀ x : ℝ, -ε < x → x < 2 * x₀ → Continuous fun t : ℝ => g (x + t * I) := by
    intro x h1 h2
    exact H.diff.continuousOn.comp_continuous (by fun_prop) fun t => by simpa using ⟨h1, h2⟩
  have hper : ∫ x in (0 : ℝ)..x₀, g (x + (y + T : ℝ) * I)
      = (∫ x in (0 : ℝ)..x₀, g (x + y * I)) + x₀ * (2 * π * I) := by
    have hci : IntervalIntegrable (fun x : ℝ => g (x + y * I)) MeasureTheory.volume 0 x₀ := by
      refine ContinuousOn.intervalIntegrable (H.diff.continuousOn.comp (by fun_prop) ?_)
      intro x hx'
      rw [uIcc_of_le hx.le] at hx'
      simpa using ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have : ∀ x ∈ [[(0 : ℝ), x₀]], g (x + (y + T : ℝ) * I) = g (x + y * I) + 2 * π * I := by
      intro x hx'
      rw [uIcc_of_le hx.le] at hx'
      rw [← H.period _ (by simp; linarith [hx'.1]) (by simp; linarith [hx'.2])]
      congr 1; push_cast; ring
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_add hci
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  rw [hper] at h
  have hre : ∀ x : ℝ, -ε < x → x < 2 * x₀ →
      ∫ t in y..(y + T), (g (x + t * I)).re = (∫ t in y..(y + T), g (x + t * I)).re := by
    intro x h1 h2
    exact (Complex.reCLM.intervalIntegral_comp_comm ((hcont x h1 h2).intervalIntegrable _ _))
  have h0 : (∫ t in y..(y + T), g ((0 : ℝ) + t * I)).re = 0 := by
    rw [← hre 0 (by linarith) (by linarith), intervalIntegral.integral_congr
      (g := fun _ => (0 : ℝ)) (fun t _ => H.re_zero _ (by simp))]
    simp
  rw [hre x₀ (by linarith) (by linarith)]
  have him := congrArg Complex.im h
  simp only [smul_eq_mul, sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, zero_im,
    mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, add_zero, mul_one, re_ofNat, im_ofNat]
        at him h0
  linarith

/-- Two-sided bound on the line `Re s = x₀`. -/
lemma bounds_line (y : ℝ) :
    2 * π / T * Real.exp (-(2 * T / x₀)) * x₀ ≤ (g (x₀ + y * I)).re ∧
      (g (x₀ + y * I)).re ≤ 2 * π / T * Real.exp (2 * T / x₀) * x₀ := by
  have hx := H.x₀_pos
  have hT := H.T_pos
  have hε := H.ε_pos
  have hc : Continuous fun t : ℝ => (g (x₀ + t * I)).re :=
    continuous_re.comp (H.diff.continuousOn.comp_continuous (by fun_prop)
      fun t => by simp; constructor <;> linarith)
  have hexp : ∀ t ∈ Icc y (y + T), Real.exp (2 / x₀ * |y - t|) ≤ Real.exp (2 * T / x₀) := by
    intro t ht
    have h1 : |y - t| = t - y := by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    rw [Real.exp_le_exp, h1]
    rw [div_mul_eq_mul_div]; gcongr; linarith [ht.2]
  have hpos : ∀ t : ℝ, 0 < (g (x₀ + t * I)).re := fun t =>
    H.re_pos _ (by simpa) (by simp; linarith)
  have hI := H.mean y
  constructor
  · have h1 : ∫ t in y..(y + T), (g (x₀ + t * I)).re
        ≤ ∫ _ in y..(y + T), Real.exp (2 * T / x₀) * (g (x₀ + y * I)).re := by
      refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => (H.harnack t y).trans ?_
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hexp t ht) (hpos y).le
    rw [hI, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    rw [Real.exp_neg]
    have he := Real.exp_pos (2 * T / x₀)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hT, mul_assoc, mul_comm _⁻¹,
        ← mul_assoc,
      ← div_eq_mul_inv, div_le_iff₀ he]
    linarith
  · have h1 : ∫ _ in y..(y + T), (Real.exp (2 * T / x₀))⁻¹ * (g (x₀ + y * I)).re
        ≤ ∫ t in y..(y + T), (g (x₀ + t * I)).re := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hc.intervalIntegrable _ _) fun t ht => ?_
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (H.harnack y t).trans (mul_le_mul_of_nonneg_right (hexp t ht) (hpos t).le)
    rw [hI, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    have he := Real.exp_pos (2 * T / x₀)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hT]
    rw [← mul_assoc, mul_comm T, mul_assoc, inv_mul_le_iff₀ he] at h1
    linarith

/-- `Re g` is bounded on the closed strip `0 ≤ Re s ≤ x₀`. -/
lemma bounded : ∃ B : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ x₀ → |(g s).re| ≤ B := by
  have hx := H.x₀_pos
  have hT := H.T_pos
  have hε := H.ε_pos
  have hK : IsCompact (Icc 0 x₀ ×ℂ Icc 0 T) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := g)
    (H.diff.continuousOn.mono fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)
  refine ⟨B, fun s h0 h1 => ?_⟩
  have hz : ∀ n : ℤ, (g (s + n * (T * I))).re = (g s).re := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have := H.period (s + n * (T * I)) (by simp; linarith) (by simp; linarith)
      rw [← ih]; push_cast at this ⊢
      rw [show s + (n + 1) * (T * I) = s + n * (T * I) + T * I by ring, this]; simp
    | pred n ih =>
      have := H.period (s + (-n - 1 : ℤ) * (T * I)) (by simp; linarith) (by simp; linarith)
      rw [← ih]; push_cast at this ⊢
      rw [show s + (-n - 1) * (T * I) + T * I = s + -n * (T * I) by ring] at this
      rw [this]; simp
  rw [← hz (-⌊s.im / T⌋)]
  refine (abs_re_le_norm _).trans (hB _ ⟨by simpa using ⟨h0, h1⟩, ?_⟩)
  have h2 := Int.floor_le (s.im / T)
  have h3 := Int.lt_floor_add_one (s.im / T)
  rw [le_div_iff₀ hT] at h2
  rw [div_lt_iff₀ hT] at h3
  simp
  constructor <;> linarith

/-- Comparison with a linear function, by Phragmén–Lindelöf. -/
lemma compare {σ m : ℝ} (hline : ∀ y : ℝ, σ * (g (x₀ + y * I)).re ≤ m * x₀) {s : ℂ}
    (h0 : 0 ≤ s.re) (h1 : s.re ≤ x₀) : σ * (g s).re ≤ m * s.re := by
  have hx := H.x₀_pos
  have hε := H.ε_pos
  let F : ℂ → ℂ := fun s => exp (σ * g s - m * s)
  have hFn : ∀ s, ‖F s‖ = Real.exp (σ * (g s).re - m * s.re) := fun s => by
    simp [F, Complex.norm_exp]
  have hclos : closure (re ⁻¹' Ioo 0 x₀) = re ⁻¹' Icc 0 x₀ := by
    rw [← closure_Ioo hx.ne, Complex.closure_preimage_re]
  have hFd : DiffContOnCl ℂ F (re ⁻¹' Ioo 0 x₀) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [hclos]
    intro z hz
    have := H.diffAt (s := z) (by linarith [hz.1]) (by linarith [hz.2])
    exact (((this.const_mul _).sub (differentiableAt_id.const_mul _)).cexp).differentiableWithinAt
  obtain ⟨B, hB⟩ := H.bounded
  have key : ‖F s‖ ≤ 1 := by
    refine PhragmenLindelof.vertical_strip hFd ?_ (fun z hz => ?_) (fun z hz => ?_) h0 h1
    · refine ⟨0, by rw [sub_zero]; exact div_pos Real.pi_pos hx, 0, ?_⟩
      refine Asymptotics.IsBigO.of_bound (Real.exp (|σ| * B + |m| * x₀)) ?_
      refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
      rw [hFn]
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      refine Real.exp_le_exp.2 ?_
      have h3 : σ * (g z).re ≤ |σ| * B := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB z hz.1.le hz.2.le) (abs_nonneg _))
      have h4 : -(m * z.re) ≤ |m| * x₀ := (neg_le_abs _).trans (by
        rw [abs_mul, abs_of_pos hz.1]; exact mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg _))
      linarith
    · rw [hFn, H.re_zero z hz, hz]; simp
    · rw [hFn, Real.exp_le_one_iff]
      have h5 : z = x₀ + z.im * I := by rw [← hz]; exact (re_add_im z).symm
      have := hline z.im
      rw [← h5] at this
      rw [hz]; linarith
  rw [hFn, Real.exp_le_one_iff] at key
  linarith

/-- The normal derivative of `Re g` on the axis. -/
theorem deriv_bounds (y : ℝ) :
    2 * π / T * Real.exp (-(2 * T / x₀)) ≤ (deriv g (y * I)).re ∧
      (deriv g (y * I)).re ≤ 2 * π / T * Real.exp (2 * T / x₀) := by
  have hx := H.x₀_pos
  have hε := H.ε_pos
  have hd := (H.diffAt (s := y * I) (by simp; linarith) (by simp; linarith)).hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => z + y * I) 1 ((0 : ℝ) : ℂ) := (hasDerivAt_id _).add_const _
  have hd' : HasDerivAt g (deriv g (y * I)) (((0 : ℝ) : ℂ) + y * I) := by simpa using hd
  have h3 : HasDerivAt (fun x : ℝ => (g (x + y * I)).re) (deriv g (y * I)).re 0 := by
    simpa using (HasDerivAt.comp ((0 : ℝ) : ℂ) hd' h2).real_of_complex
  have hslope := h3.tendsto_slope_zero_right
  have hz : (g (((0 : ℝ) : ℂ) + y * I)).re = 0 := H.re_zero _ (by simp)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ x₀ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx)] with t h1 h2
    exact ⟨h1, h2⟩
  constructor
  · refine ge_of_tendsto hslope (hev.mono fun t ht => ?_)
    have := H.compare (σ := -1) (m := -(2 * π / T * Real.exp (-(2 * T / x₀))))
      (fun y => by linarith [(H.bounds_line y).1]) (s := t + y * I)
      (by simpa using ht.1.le) (by simpa using ht.2)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at this
    rw [zero_add, hz, sub_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht.1]
    linarith
  · refine le_of_tendsto hslope (hev.mono fun t ht => ?_)
    have := H.compare (σ := 1) (m := 2 * π / T * Real.exp (2 * T / x₀))
      (fun y => by linarith [(H.bounds_line y).2]) (s := t + y * I)
      (by simpa using ht.1.le) (by simpa using ht.2)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at this
    rw [zero_add, hz, sub_zero, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ ht.1]
    linarith

/-- `y ↦ Im g(iy)` has derivative `Re g'(iy)`. -/
lemma hasDerivAt_im (y : ℝ) : HasDerivAt (fun y : ℝ => (g (y * I)).im) (deriv g (y * I)).re y := by
  have hx := H.x₀_pos
  have hε := H.ε_pos
  have h1 := (H.diffAt (s := y * I) (by simp; linarith) (by simp; linarith)).hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => z * I) I (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).mul_const I
  have h3 := ((HasDerivAt.comp (y : ℂ) h1 h2).const_mul (-I)).real_of_complex
  have e1 : (fun x : ℝ => (-I * (g ∘ fun z : ℂ => z * I) x).re) = fun y : ℝ => (g (y * I)).im := by
    ext x; simp
  have e2 : (-I * (deriv g (y * I) * I)).re = (deriv g (y * I)).re := by
    simp
  rw [e2] at h3
  exact e1 ▸ h3

end Lift

/--
**Lemma 3.4, analytic core.** If a map `a` of the line satisfies `a(Im g₁(iy)) = Im g(iy)`, where
`g` has period `2π` and `g₁` has period `4π`, then `0 < a' ≤ 2 exp(12π/x₀)`. -/
theorem circle_map_deriv_le {g g₁ : ℂ → ℂ} {x₀ ε : ℝ} (H : Lift g x₀ ε (2 * π))
    (H₁ : Lift g₁ x₀ ε (4 * π)) {a : ℝ → ℝ}
    (ha : ∀ y : ℝ, a (g₁ (y * I)).im = (g (y * I)).im) {y a' : ℝ}
    (hd : HasDerivAt a a' (g₁ (y * I)).im) : 0 < a' ∧ a' ≤ 2 * Real.exp (12 * π / x₀) :=
  by
  have hpi := Real.pi_pos
  have h1 := HasDerivAt.comp y hd (H₁.hasDerivAt_im y)
  have h2 : (a ∘ fun y : ℝ => (g₁ (y * I)).im) = fun y : ℝ => (g (y * I)).im := funext ha
  rw [h2] at h1
  have h3 := h1.unique (H.hasDerivAt_im y)
  obtain ⟨l, u⟩ := H.deriv_bounds y
  obtain ⟨l₁, -⟩ := H₁.deriv_bounds y
  have e1 : 2 * π / (2 * π) = 1 := by field_simp
  have e2 : 2 * π / (4 * π) = 1 / 2 := by field_simp; norm_num
  rw [e1, one_mul] at l u
  rw [e2] at l₁
  set d := (deriv g₁ (y * I)).re
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) l₁
  have hg0 : 0 < (deriv g (y * I)).re := lt_of_lt_of_le (Real.exp_pos _) l
  have hpos : 0 < a' := by by_contra hc; push Not at hc; nlinarith
  refine ⟨hpos, ?_⟩
  have h4 : a' * (1 / 2 * Real.exp (-(2 * (4 * π) / x₀))) ≤ Real.exp (2 * (2 * π) / x₀) :=
    (mul_le_mul_of_nonneg_left l₁ hpos.le).trans (h3.le.trans u)
  have h5 :
    Real.exp (12 * π / x₀) = Real.exp (2 * (2 * π) / x₀) * Real.exp (2 * (4 * π) / x₀) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h5]
  have h6 : Real.exp (-(2 * (4 * π) / x₀)) * Real.exp (2 * (4 * π) / x₀) = 1 := by
    rw [← Real.exp_add]; simp
  have he := Real.exp_pos (2 * (4 * π) / x₀)
  calc
    a' =
        2 * (a' * (1 / 2 * Real.exp (-(2 * (4 * π) / x₀)))) * Real.exp (2 * (4 * π) / x₀) :=
      by linear_combination (-a') * h6
    _ ≤ 2 * Real.exp (2 * (2 * π) / x₀) * Real.exp (2 * (4 * π) / x₀) := by gcongr
    _ = _ := by ring

/-- In terms of `L`: a strip of width `2π²/L` allows `1/x₀ ≤ 1 + L/π²`, so
`log a' ≤ C (1 + L)` with the explicit constant `C = 12π + 1`. -/
theorem log_deriv_le {L x₀ a' : ℝ} (hL : 0 ≤ L) (hx : 1 / x₀ ≤ 1 + L / π ^ 2) (ha : 0 < a')
    (h : a' ≤ 2 * Real.exp (12 * π / x₀)) : Real.log a' ≤ (12 * π + 1) * (1 + L) := by
  have hpi := Real.pi_gt_three
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 : 12 * π / x₀ ≤ 12 * π * (1 + L / π ^ 2) := by
    rw [div_eq_mul_one_div]; gcongr
  have h3 : L / π ^ 2 ≤ L := div_le_self hL (by nlinarith)
  have h4 := Real.log_two_lt_d9
  nlinarith

end MLC.Harnack
