/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Real

/-! The polynomial bound obtained by closing the contact-mass recurrence in §7. -/

public section

namespace FPPFluctuations.BoundJ

open Filter
open scoped ENNReal

/-- Above a common threshold, both coefficients of the normalized recurrence are at most
one half. -/
private theorem close_rpow_coefficients (C₇ c₇ h₂ d : ℝ) (hc₇ : 0 < c₇) (hd : C₇ + 1 ≤ d) :
    ∃ h₁ : ℝ, h₂ ≤ h₁ ∧ 2 ≤ h₁ ∧ ∀ x : ℝ, h₁ ≤ x →
      x ^ (C₇ - d) ≤ 1 / 2 ∧
        Real.exp (-(c₇ * Real.log x ^ 2)) * x ^ (5999 * d) ≤ 1 / 2 := by
  let L : ℝ := (5999 * d + 1) / c₇
  refine ⟨max h₂ (max 2 (Real.exp L)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro x hx
  have hx₂ : 2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₀ : 0 < x := by linarith only [hx₂]
  have hx₁ : 1 ≤ x := by linarith only [hx₂]
  have hL : L ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).2
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hlinear : 5999 * d + 1 ≤ Real.log x * c₇ := (div_le_iff₀ hc₇).1 hL
  have hquad := mul_le_mul_of_nonneg_right hlinear (Real.log_nonneg hx₁)
  have hhalf : Real.exp (-Real.log x) ≤ 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log hx₀, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx₂
  constructor
  · rw [Real.rpow_def_of_pos hx₀]
    refine (Real.exp_le_exp.mpr ?_).trans hhalf
    simpa only [mul_neg, mul_one] using
      (mul_le_mul_of_nonneg_left (show C₇ - d ≤ -1 by linarith only [hd])
        (Real.log_nonneg hx₁))
  · rw [Real.rpow_def_of_pos hx₀, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hhalf
    nlinarith only [hquad]

/-- Iteration on a domain preserved by the scale map leaves a geometric remainder
when the normalized function has a uniform upper bound there. -/
private theorem close_le_one_of_half_step {D : Set ℝ} {j scale : ℝ → ℝ} {B : ℝ}
    (hscale : ∀ x ∈ D, scale x ∈ D) (hstep : ∀ x ∈ D, j x ≤ 1 / 2 + j (scale x) / 2)
    (hbound : ∀ x ∈ D, j x ≤ B) :
    ∀ x ∈ D, j x ≤ 1 := by
  have hiter (N : ℕ) : ∀ x ∈ D, j x ≤ 1 + (1 / 2 : ℝ) ^ N * B := by
    induction N with
    | zero =>
        intro x hx
        rw [pow_zero, one_mul]
        linarith only [hbound x hx]
    | succ N ih =>
        intro x hx
        calc
          j x ≤ 1 / 2 + j (scale x) / 2 := hstep x hx
          _ ≤ 1 / 2 + (1 + (1 / 2 : ℝ) ^ N * B) / 2 :=
            add_le_add (le_refl (1 / 2))
              (div_le_div_of_nonneg_right (ih _ (hscale x hx)) (by norm_num))
          _ = 1 + (1 / 2 : ℝ) ^ (N + 1) * B := by rw [pow_succ]; ring
  have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun N : ℕ => 1 + (1 / 2 : ℝ) ^ N * B) atTop (nhds 1) := by
    simpa only [zero_mul, add_zero] using (hpow.mul_const B).const_add 1
  intro x hx
  exact ge_of_tendsto' hlim (fun N => hiter N x hx)

/-- **BOUNDJ-C** (l.784–785), pure real analysis. For `d > max(C₇, 3) + 4`, `j(h) = f(h)/h^d`
satisfies `j(h) ≤ 1/2 + j(h^6000)/2` for `h ≥ h₁`; iterate along `h, h^6000, …`; the crude bound
`K h³` (any `K`, so uniform in `n`) kills the remainder. -/
theorem le_rpow_of_rec (C₇ c₇ h₂ : ℝ) (hc₇ : 0 < c₇) :
    ∃ C h₁ : ℝ, ∀ (f : ℝ → ℝ≥0∞) (K : ℝ),
      (∀ h : ℝ, h₂ ≤ h → f h ≤ ENNReal.ofReal (h ^ C₇) +
        ENNReal.ofReal (Real.exp (-(c₇ * Real.log h ^ 2))) * f (h ^ (6000 : ℝ))) →
      (∀ h : ℝ, 1 ≤ h → f h ≤ ENNReal.ofReal (K * h ^ (3 : ℝ))) →
      ∀ h : ℝ, h₁ ≤ h → f h ≤ ENNReal.ofReal (C * h ^ C) := by
  let d : ℝ := max C₇ 3 + 5
  have hdC : C₇ + 1 ≤ d := by dsimp [d]; linarith only [le_max_left C₇ (3 : ℝ)]
  have hd₃ : 3 ≤ d := by dsimp [d]; linarith only [le_max_right C₇ (3 : ℝ)]
  obtain ⟨h₁, hh₂, hh₁, hcoeff⟩ := close_rpow_coefficients C₇ c₇ h₂ d hc₇ hdC
  refine ⟨d, h₁, ?_⟩
  intro f K hrec hcrude h hh
  let B : ℝ := max K 0
  let j (x : ℝ) : ℝ := (f x).toReal * x ^ (-d)
  let scale (x : ℝ) : ℝ := x ^ (6000 : ℝ)
  let D : Set ℝ := {x | h₁ ≤ x}
  have hone (x : ℝ) (hx : x ∈ D) : 1 ≤ x :=
    (show (1 : ℝ) ≤ 2 by norm_num).trans (hh₁.trans hx)
  have hscale (x : ℝ) (hx : x ∈ D) : scale x ∈ D := by
    change h₁ ≤ scale x
    refine le_trans hx ?_
    change x ≤ x ^ (6000 : ℝ)
    exact (Real.rpow_one x).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (hone x hx) (by norm_num))
  have hfinite (x : ℝ) (hx : x ∈ D) : f x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcrude x (hone x hx))
  have hbound (x : ℝ) (hx : x ∈ D) : j x ≤ B := by
    have hx₀ : 0 < x := zero_lt_one.trans_le (hone x hx)
    have hpower : 0 ≤ x ^ (3 : ℝ) := Real.rpow_nonneg hx₀.le _
    have hB : 0 ≤ B := le_max_right _ _
    have hreal : (f x).toReal ≤ B * x ^ (3 : ℝ) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB hpower)
        ((hcrude x (hone x hx)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpower)))
    calc
      j x ≤ (B * x ^ (3 : ℝ)) * x ^ (-d) :=
        mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg hx₀.le _)
      _ = B * x ^ (3 - d) := by rw [mul_assoc, ← Real.rpow_add hx₀, sub_eq_add_neg]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (hone x hx) (sub_nonpos.mpr hd₃)) hB
      _ = B := mul_one B
  have hstep (x : ℝ) (hx : x ∈ D) : j x ≤ 1 / 2 + j (scale x) / 2 := by
    have hx₀ : 0 < x := zero_lt_one.trans_le (hone x hx)
    let e : ℝ := Real.exp (-(c₇ * Real.log x ^ 2))
    have he : 0 ≤ e := (Real.exp_pos _).le
    have hreal : (f x).toReal ≤ x ^ C₇ + e * (f (scale x)).toReal := by
      have hnext := hfinite (scale x) (hscale x hx)
      have hr : f x ≤ ENNReal.ofReal (x ^ C₇) + ENNReal.ofReal e * f (scale x) :=
        hrec x (hh₂.trans hx)
      calc
        (f x).toReal ≤ (ENNReal.ofReal (x ^ C₇) + ENNReal.ofReal e * f (scale x)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnext⟩) hr
        _ ≤ x ^ C₇ + e * (f (scale x)).toReal := by
          simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hx₀.le C₇),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal he] using
            (ENNReal.toReal_add_le (a := ENNReal.ofReal (x ^ C₇))
              (b := ENNReal.ofReal e * f (scale x)))
    have hpower : scale x ^ (-d) * x ^ (5999 * d) = x ^ (-d) := by
      dsimp [scale]
      rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
      congr 1
      ring
    have hj : 0 ≤ j (scale x) :=
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx₀.le _) _)
    obtain ⟨hfirst, hsecond⟩ := hcoeff x hx
    calc
      j x ≤ (x ^ C₇ + e * (f (scale x)).toReal) * x ^ (-d) :=
        mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg hx₀.le _)
      _ = x ^ (C₇ - d) + (e * x ^ (5999 * d)) * j (scale x) := by
        rw [add_mul, ← Real.rpow_add hx₀, ← sub_eq_add_neg, ← hpower]
        dsimp only [j]
        ring
      _ ≤ 1 / 2 + (1 / 2) * j (scale x) :=
        add_le_add hfirst (mul_le_mul_of_nonneg_right hsecond hj)
      _ = 1 / 2 + j (scale x) / 2 := by ring
  have hj := close_le_one_of_half_step hscale hstep hbound h hh
  have hh₀ : 0 < h := zero_lt_one.trans_le (hone h hh)
  have hcancel : h ^ (-d) * h ^ d = 1 := by
    rw [← Real.rpow_add hh₀, neg_add_cancel, Real.rpow_zero]
  have hreal : (f h).toReal ≤ h ^ d := by
    have hmul := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hh₀.le d)
    simpa only [j, mul_assoc, hcancel, mul_one, one_mul] using hmul
  rw [← ENNReal.ofReal_toReal (hfinite h hh)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (f h).toReal ≤ h ^ d := hreal
    _ = 1 * h ^ d := (one_mul _).symm
    _ ≤ d * h ^ d :=
      mul_le_mul_of_nonneg_right ((show (1 : ℝ) ≤ 3 by norm_num).trans hd₃)
        (Real.rpow_nonneg hh₀.le d)

end FPPFluctuations.BoundJ
