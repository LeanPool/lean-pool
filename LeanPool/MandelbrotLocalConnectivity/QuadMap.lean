/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
# The conformal map of a strip with a marked interval onto a rectangle

`quadMap : CanonProof.QuadMap`, with no hypothesis. After an affine map the strip is `0 < Im z <
π` and the interval is `(-c, c) + iπ`. The map is the elliptic integral

`F(z) = ∫₀^z dζ / √(2 (cosh ζ + cosh c))`, and `2 (cosh ζ + cosh c) = 4 cosh ((ζ + c) / 2) cosh
((ζ - c) / 2)`.

* In the strip both factors have positive real part, with the product of the roots of positive
  real part too: `Re F' > 0`, so `F` is injective on the convex strip, `Im F` grows on vertical
  lines and
  `Re F` on horizontal lines.
* `F` is continuous on the closed strip (dominated convergence along the segments from `0`), and
  tends to `±L` at the two ends.
* On the boundary `F'` is real or imaginary: `F` maps the four sides to the four sides of the
  rectangle `(-L, L) × (0, T)`. So the modulus does not have to be prescribed: it is `2 L / T`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.QuadMap

/-! ## 1. The integrand -/

/-- the two factors -/
def x₁ (c : ℝ) (z : ℂ) : ℂ := cosh ((z + c) / 2)
/-- The second coordinate function of the quadrilateral model. -/
def x₂ (c : ℝ) (z : ℂ) : ℂ := cosh ((z - c) / 2)

/-- `1 / √(2 (cosh z + cosh c))` -/
def G (c : ℝ) (z : ℂ) : ℂ := 1 / 2 * exp (-(log (x₁ c z) + log (x₂ c z)) / 2)

/-- the closed strip -/
def Cl : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ π}
/-- the symmetric open strip -/
def Dd : Set ℂ := {z | -π < z.im ∧ z.im < π}

variable {c : ℝ} {z : ℂ}

lemma cosh_eq (w : ℂ) :
    cosh w =
      ((Real.cosh w.re * Real.cos w.im : ℝ) : ℂ) +
        ((Real.sinh w.re * Real.sin w.im : ℝ) : ℂ) * I :=
  by
  conv_lhs => rw [← re_add_im w, cosh_add, cosh_mul_I, sinh_mul_I]
  push_cast; ring

lemma cosh_re' (w : ℂ) : (cosh w).re = Real.cosh w.re * Real.cos w.im := by
  rw [cosh_eq]; simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

lemma cosh_im' (w : ℂ) : (cosh w).im = Real.sinh w.re * Real.sin w.im := by
  rw [cosh_eq]; simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

lemma sinh_le_norm (w : ℂ) : |Real.sinh w.re| ≤ ‖cosh w‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm, normSq_apply, cosh_re', cosh_im']
  nlinarith [Real.sin_sq_add_cos_sq w.im, Real.cosh_sq w.re, sq_nonneg (Real.cos w.im)]

lemma w_im (c : ℝ) (z : ℂ) :
    ((z + c) / 2).im = z.im / 2 ∧
      ((z - c) / 2).im = z.im / 2 ∧
        ((z + c) / 2).re = (z.re + c) / 2 ∧ ((z - c) / 2).re = (z.re - c) / 2 :=
  by
  have h : ∀ u : ℂ, u / 2 = u / ((2 : ℝ) : ℂ) := fun u => by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;>
    first
    | (rw [div_ofReal_re]; simp)
    | (rw [div_ofReal_im]; simp)

lemma re_pos (hz : z ∈ Dd) : 0 < (x₁ c z).re ∧ 0 < (x₂ c z).re :=
  by
  obtain ⟨h1, h2, h3, h4⟩ := w_im c z
  have hc : 0 < Real.cos (z.im / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [x₁, x₂, cosh_re', cosh_re', h1, h2]
  exact ⟨mul_pos (Real.cosh_pos _) hc, mul_pos (Real.cosh_pos _) hc⟩

lemma re_nonneg (hz : -π ≤ z.im ∧ z.im ≤ π) : 0 ≤ (x₁ c z).re ∧ 0 ≤ (x₂ c z).re :=
  by
  obtain ⟨h1, h2, h3, h4⟩ := w_im c z
  have hc : 0 ≤ Real.cos (z.im / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [x₁, x₂, cosh_re', cosh_re', h1, h2]
  exact ⟨mul_nonneg (Real.cosh_pos _).le hc, mul_nonneg (Real.cosh_pos _).le hc⟩

lemma x_cont (c : ℝ) : Continuous (x₁ c) ∧ Continuous (x₂ c) := by
  constructor
  · unfold x₁; exact continuous_cosh.comp (by fun_prop)
  · unfold x₂; exact continuous_cosh.comp (by fun_prop)

lemma G_contAt (h1 : x₁ c z ∈ slitPlane) (h2 : x₂ c z ∈ slitPlane) : ContinuousAt (G c) z := by
  have e1 := (x_cont c).1.continuousAt.clog (x := z) h1
  have e2 := (x_cont c).2.continuousAt.clog (x := z) h2
  exact continuousAt_const.mul (((e1.add e2).neg.div_const 2).cexp)

lemma G_diff : DifferentiableOn ℂ (G c) Dd := fun z hz =>
  by
  obtain ⟨h1, h2⟩ := re_pos (c := c) hz
  have d1 : DifferentiableAt ℂ (x₁ c) z := by unfold x₁; fun_prop
  have d2 : DifferentiableAt ℂ (x₂ c) z := by unfold x₂; fun_prop
  exact
    ((((d1.clog (.inl h1)).add (d2.clog (.inl h2))).neg.div_const 2).cexp.const_mul
        (1 / 2)).differentiableWithinAt

lemma G_re_im (c : ℝ) (z : ℂ) :
    (G c z).re =
        1 / 2 *
          (Real.exp (-(Real.log ‖x₁ c z‖ + Real.log ‖x₂ c z‖) / 2) *
            Real.cos ((arg (x₁ c z) + arg (x₂ c z)) / 2)) ∧
      (G c z).im =
        -(1 / 2 *
            (Real.exp (-(Real.log ‖x₁ c z‖ + Real.log ‖x₂ c z‖) / 2) *
              Real.sin ((arg (x₁ c z) + arg (x₂ c z)) / 2))) :=
  by
  have h :
    -(log (x₁ c z) + log (x₂ c z)) / 2 =
      ((-(Real.log ‖x₁ c z‖ + Real.log ‖x₂ c z‖) / 2 : ℝ) : ℂ) +
        ((-((arg (x₁ c z) + arg (x₂ c z)) / 2) : ℝ) : ℂ) * I :=
    by
    apply Complex.ext
    · simp [log_re]
    · simp [log_im]
      ring
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  constructor
  · rw [G, h2, re_ofReal_mul, h, exp_re];
    simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re,
      I_im, mul_zero, mul_one, add_zero, zero_add, Real.cos_neg]
  · rw [G, h2, im_ofReal_mul, h, exp_im];
    simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re,
      I_im, mul_zero, mul_one, add_zero, zero_add, Real.sin_neg];
    ring

lemma G_norm (c : ℝ) (z : ℂ) :
    ‖G c z‖ = 1 / 2 * Real.exp (-(Real.log ‖x₁ c z‖ + Real.log ‖x₂ c z‖) / 2) :=
  by
  rw [G, norm_mul, norm_exp]
  congr 1
  · norm_num
  · congr 1
    have h : ∀ u : ℂ, (u / 2).re = u.re / 2 := fun u => by
      rw [show u / 2 = u / ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
    rw [h, neg_re, add_re, log_re, log_re]

/-- a lower bound for the product gives an upper bound for `G` -/
lemma G_le {m : ℝ} (hm : 0 < m) (h : m ≤ ‖x₁ c z‖ * ‖x₂ c z‖) :
    ‖G c z‖ ≤ 1 / 2 * m ^ (-(1 / 2) : ℝ) :=
  by
  have h0 := hm.trans_le h
  have h1 : 0 < ‖x₁ c z‖ :=
    (norm_nonneg _).lt_of_ne fun e => by rw [← e, zero_mul] at h0; exact lt_irrefl _ h0
  have h2 : 0 < ‖x₂ c z‖ :=
    (norm_nonneg _).lt_of_ne fun e => by rw [← e, mul_zero] at h0; exact lt_irrefl _ h0
  rw [G_norm, ← Real.log_mul h1.ne' h2.ne', Real.rpow_def_of_pos hm]
  gcongr
  have := Real.log_le_log hm h
  linarith

lemma G_re_pos (hz : z ∈ Dd) : 0 < (G c z).re :=
  by
  obtain ⟨h1, h2⟩ := re_pos (c := c) hz
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl h1))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl h2))
  rw [(G_re_im c z).1]
  have :=
    Real.cos_pos_of_mem_Ioo (x := (arg (x₁ c z) + arg (x₂ c z)) / 2)
      ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  positivity

/-- the reflection `z ↦ -zBar` -/
def rf (z : ℂ) : ℂ := -(starRingEnd ℂ) z

lemma x_rf (c : ℝ) (z : ℂ) :
    x₁ c (rf z) = (starRingEnd ℂ) (x₂ c z) ∧ x₂ c (rf z) = (starRingEnd ℂ) (x₁ c z) :=
  by
  constructor
  · rw [x₁, x₂, ← cosh_conj, ← cosh_neg]; congr 1;
    simp only [rf, map_div₀, map_sub, conj_ofReal, map_ofNat]; ring
  · rw [x₁, x₂, ← cosh_conj, ← cosh_neg]; congr 1;
    simp only [rf, map_div₀, map_add, conj_ofReal, map_ofNat]; ring

lemma log_conj' {x : ℂ} (hx : 0 ≤ x.re) : log ((starRingEnd ℂ) x) = (starRingEnd ℂ) (log x) := by
  have h : arg x ≠ π := fun h => by
    have := abs_arg_le_pi_div_two_iff.2 hx
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  exact log_conj x h

lemma G_rf (hz : -π ≤ z.im ∧ z.im ≤ π) : G c (rf z) = (starRingEnd ℂ) (G c z) :=
  by
  obtain ⟨p1, p2⟩ := re_nonneg (c := c) hz
  have e1 : log (x₁ c (rf z)) = (starRingEnd ℂ) (log (x₂ c z)) := by
    rw [(x_rf c z).1, log_conj' p2]
  have e2 : log (x₂ c (rf z)) = (starRingEnd ℂ) (log (x₁ c z)) := by
    rw [(x_rf c z).2, log_conj' p1]
  have e3 :
    ∀ a b : ℂ,
      -((starRingEnd ℂ) b + (starRingEnd ℂ) a) / 2 = (starRingEnd ℂ) (-(a + b) / 2) :=
    fun a b => by simp only [map_div₀, map_neg, map_add, map_ofNat]; ring
  have e4 : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by simp only [map_div₀, map_one, map_ofNat]
  unfold G
  rw [e1, e2, e3, exp_conj, map_mul, e4]

/-- the bound along the segments from `0` -/
lemma G_seg (hc : 0 < c) (hz : z ∈ Cl) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖G c (t * z)‖ ≤ 1 / 2 * (Real.sinh (c / 2) * (1 - t)) ^ (-(1 / 2) : ℝ) :=
  by
  have hs : 0 < Real.sinh (c / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h1t : 0 < 1 - t := by linarith [ht.2]
  refine G_le (mul_pos hs h1t) ?_
  obtain ⟨e1, e2, e3, e4⟩ := w_im c (t * z)
  have him : ((t : ℂ) * z).im = t * z.im := by simp
  have hb0 : 0 ≤ t * z.im / 2 := by have := mul_nonneg ht.1 hz.1; linarith
  have hb1 : t * z.im / 2 ≤ t * (π / 2) := by nlinarith [ht.1, hz.2]
  have hcos : 1 - t ≤ Real.cos (t * z.im / 2) :=
    by
    have h2 := Real.one_sub_mul_le_cos hb0 (hb1.trans (by nlinarith [ht.2, Real.pi_pos]))
    have h3 : 2 / π * (t * z.im / 2) ≤ t := by
      calc
        2 / π * (t * z.im / 2) ≤ 2 / π * (t * (π / 2)) := by gcongr
        _ = t := by field_simp
    linarith
  have hco : ∀ w : ℂ, w.im = t * z.im / 2 → 1 - t ≤ ‖cosh w‖ := fun w hw =>
    by
    refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
    rw [cosh_re', hw]
    nlinarith [Real.one_le_cosh w.re]
  have hsh : ∀ w : ℂ, c / 2 ≤ |w.re| → Real.sinh (c / 2) ≤ ‖cosh w‖ := fun w hw =>
    by
    refine le_trans ?_ (sinh_le_norm w)
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 hw
  rw [him] at e1 e2
  rcases le_total 0 ((t : ℂ) * z).re with h | h
  · refine mul_le_mul (hsh _ ?_) (hco _ e2) h1t.le (norm_nonneg _)
    rw [e3, abs_of_nonneg (by linarith)]; linarith
  · rw [mul_comm]
    refine mul_le_mul (hco _ e1) (hsh _ ?_) hs.le (norm_nonneg _)
    rw [e4, abs_of_nonpos (by linarith)]; linarith

/-- the decay at the two ends -/
lemma G_far (hc : 0 < c) (hz : c + 2 ≤ |z.re|) : ‖G c z‖ ≤ 2 * Real.exp (-|z.re| / 2) :=
  by
  have hsh : ∀ w : ℂ, 1 ≤ |w.re| → Real.exp |w.re| / 4 ≤ ‖cosh w‖ := fun w hw =>
    by
    refine le_trans ?_ (sinh_le_norm w)
    rw [Real.abs_sinh, Real.sinh_eq]
    have h1 : Real.exp (-|w.re|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 2 ≤ Real.exp |w.re| := by linarith [Real.add_one_le_exp |w.re|]
    linarith
  obtain ⟨-, -, e3, e4⟩ := w_im c z
  have key :
    1 ≤ |((z + c) / 2).re| ∧
      1 ≤ |((z - c) / 2).re| ∧ |((z + c) / 2).re| + |((z - c) / 2).re| = |z.re| :=
    by
    rw [e3, e4]
    rcases abs_cases z.re with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hz ⊢
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith, by ring⟩
    · rw [h1] at hz ⊢
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      exact ⟨by linarith, by linarith, by ring⟩
  have h3 : Real.exp |z.re| / 16 ≤ ‖x₁ c z‖ * ‖x₂ c z‖ := by
    calc
      Real.exp |z.re| / 16 =
          Real.exp |((z + c) / 2).re| / 4 * (Real.exp |((z - c) / 2).re| / 4) :=
        by rw [← key.2.2, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (hsh _ key.1) (hsh _ key.2.1) (by positivity) (norm_nonneg _)
  refine (G_le (by positivity) h3).trans (le_of_eq ?_)
  rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
    show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  rw [show (2 : ℝ) * (-(1 / 2)) = -1 by norm_num, Real.rpow_neg_one,
    show |z.re| * -(1 / 2) = -|z.re| / 2 by ring]
  field_simp; norm_num

end MLC.QuadMap
