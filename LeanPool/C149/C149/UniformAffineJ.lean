/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# DRE26 affine integral in the finite threshold variable

Exact source DRE26 equation (11), in the finite q-variable after the stated
low-threshold substitution. No final affine inequality is assumed.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace C149.UniformAffineJ

/-- A logarithmic antiderivative for the DRE26 integrand in the finite threshold coordinate. -/
def primitive (c r b q : ℝ) : ℝ :=
  -b * (1 + c*r) / 2 * Real.log (1-c*q) -
    b * (1-c*r) / 2 * Real.log (1+c*q)

lemma denominator_pos (c q : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 < 1-c^2*q^2 := by
  have hcq0 : 0 ≤ c*q := mul_nonneg hc.le hq
  have hcq1 : c*q < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hc.le hq1) hc1
  nlinarith

lemma primitive_hasDerivAt (c r b q : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    HasDerivAt (primitive c r b) (b*c^2*(q+r)/(1-c^2*q^2)) q := by
  have hden : 1-c^2*q^2 ≠ 0 := (denominator_pos c q hc hc1 hq hq1).ne'
  have hcq : c*q < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hc.le hq1) hc1
  have hm : 1-c*q ≠ 0 := by linarith
  have hp : 1+c*q ≠ 0 := by nlinarith
  have hdminus := (((hasDerivAt_id q).const_mul c).const_sub 1).log hm
  have hdplus := (((hasDerivAt_id q).const_mul c).const_add 1).log hp
  have hh := (hdminus.const_mul (-b*(1+c*r)/2)).sub
    (hdplus.const_mul (b*(1-c*r)/2))
  convert hh using 1
  · rfl
  · simp only [id_eq]
    field_simp [hm, hp, hden]
    ring

/-- The exact scalar J(r,c) integral from source (11), including r=0 and
the full endpoint q=1. Every denominator stays positive because c<1. -/
theorem source_J_integral
    (c r : ℝ) (hc : 0 < c) (hc1 : c < 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    let b := (1-c^2)/(1-c^2*r^2)
    (∫ q in r..1, b*c^2*(q+r)/(1-c^2*q^2)) =
      b * (-(1/2 : ℝ)*Real.log b +
        c*r*(Real.artanh c - Real.artanh (c*r))) := by
  intro b
  have hrle : r ≤ 1 := hr1.le
  have hderiv (q : ℝ) (hq : q ∈ uIcc r 1) :
      HasDerivAt (primitive c r b) (b*c^2*(q+r)/(1-c^2*q^2)) q := by
    have hq' : q ∈ Icc r 1 := by simpa only [uIcc_of_le hrle] using hq
    exact primitive_hasDerivAt c r b q hc hc1 (hr.trans hq'.1) hq'.2
  have hcont : ContinuousOn (fun q : ℝ => b*c^2*(q+r)/(1-c^2*q^2)) (uIcc r 1) := by
    intro q hq
    have hq' : q ∈ Icc r 1 := by simpa only [uIcc_of_le hrle] using hq
    have hd : 1-c^2*q^2 ≠ 0 := (denominator_pos c q hc hc1 (hr.trans hq'.1) hq'.2).ne'
    exact (by fun_prop (disch := exact hd) : ContinuousAt
      (fun q : ℝ => b*c^2*(q+r)/(1-c^2*q^2)) q).continuousWithinAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hInt]
  have hm : 0 < 1-c := by linarith
  have hp : 0 < 1+c := by linarith
  have hcr0 : 0 ≤ c*r := mul_nonneg hc.le hr
  have hcr1 : c*r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hc.le hrle) hc1
  have hmr : 0 < 1-c*r := by linarith
  have hpr : 0 < 1+c*r := by linarith
  have ha : 0 < 1-c^2 := by simpa using denominator_pos c 1 hc hc1 zero_le_one le_rfl
  have hdr : 0 < 1-c^2*r^2 := denominator_pos c r hc hc1 hr hrle
  have hlogA : Real.log (1-c^2) = Real.log (1-c) + Real.log (1+c) := by
    rw [← Real.log_mul hm.ne' hp.ne']
    congr 1
    ring
  have hlogR : Real.log (1-c^2*r^2) = Real.log (1-c*r) + Real.log (1+c*r) := by
    rw [← Real.log_mul hmr.ne' hpr.ne']
    congr 1
    ring
  have hlogb : Real.log b = Real.log (1-c) + Real.log (1+c) -
      (Real.log (1-c*r) + Real.log (1+c*r)) := by
    rw [show b = (1-c^2)/(1-c^2*r^2) from rfl,
      Real.log_div ha.ne' hdr.ne', hlogA, hlogR]
  have hatc : Real.artanh c = (1/2 : ℝ) * (Real.log (1+c) - Real.log (1-c)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hc1.le⟩, Real.log_div hp.ne' hm.ne']
  have hatcr : Real.artanh (c*r) = (1/2 : ℝ) * (Real.log (1+c*r) - Real.log (1-c*r)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hcr1.le⟩, Real.log_div hpr.ne' hmr.ne']
  rw [hlogb, hatc, hatcr]
  simp only [primitive, mul_one]
  ring

end C149.UniformAffineJ
