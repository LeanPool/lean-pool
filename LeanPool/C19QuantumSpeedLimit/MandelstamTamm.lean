/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-! # Finite-mode Mandelstam–Tamm orthogonalization bound -/

@[expose] public section

namespace C19SpeedLimit

open Complex Finset

noncomputable section

/-- The elementary cosine lower support with tangencies at ±π/2. -/
theorem cosine_support (x : ℝ) : Real.pi / 4 - x ^ 2 / Real.pi ≤ Real.cos x := by
  let f : ℝ → ℝ := fun y => Real.cos y + y ^ 2 / Real.pi
  have hd (y : ℝ) : HasDerivAt f (-Real.sin y + 2 / Real.pi * y) y := by
    convert (Real.hasDerivAt_cos y).add (((hasDerivAt_id y).pow 2).div_const Real.pi)
      using 1
    · rfl
    · simp; ring
  have hmin : f (Real.pi / 2) = Real.pi / 4 := by
    simp only [f, Real.cos_pi_div_two, zero_add]
    field_simp
    ring
  have hleft : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc ..)
      ((Real.continuous_cos.add ((continuous_id.pow 2).div_const Real.pi)).continuousOn)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        linarith [Real.mul_le_sin hy.1.le hy.2.le])
  have hright : MonotoneOn f (Set.Ici (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((Real.continuous_cos.add ((continuous_id.pow 2).div_const Real.pi)).continuousOn)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        have h : 1 ≤ 2 / Real.pi * y := by
          rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
          linarith [Set.mem_Ioi.mp hy]
        linarith [Real.sin_le_one y])
  have hp : 0 ≤ Real.pi / 2 := by positivity
  have hx : f (Real.pi / 2) ≤ f |x| := by
    by_cases hb : |x| ≤ Real.pi / 2
    · exact hleft ⟨abs_nonneg _, hb⟩ ⟨hp, le_rfl⟩ hb
    · exact hright (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_not_ge hb)) (le_of_not_ge hb)
  rw [hmin] at hx
  simpa [f, Real.cos_abs, sq_abs, sub_le_iff_le_add, add_comm] using hx

variable {ι : Type*} [Fintype ι]

/-- Mean frequency of a normalized set of mode weights. -/
def mean (p ω : ι → ℝ) : ℝ := ∑ j, p j * ω j

/-- Frequency variance of the same weights. -/
def variance (p ω : ι → ℝ) : ℝ := ∑ j, p j * (ω j - mean p ω) ^ 2

/-- The phase convention uses exp(+iωt). Reversing the sign conjugates this overlap. -/
def overlap (p ω : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ j, (p j : ℂ) * Complex.exp (((t * ω j : ℝ) : ℂ) * I)

private theorem exp_re (x : ℝ) : (Complex.exp ((x : ℂ) * I)).re = Real.cos x :=
  Complex.exp_ofReal_mul_I_re x

theorem variance_nonneg (p ω : ι → ℝ) (hp : ∀ j, 0 ≤ p j) : 0 ≤ variance p ω :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)

private theorem mean_center_overlap (p ω : ι → ℝ) (t : ℝ) :
    overlap p (fun j => ω j - mean p ω) t =
      overlap p ω t * Complex.exp (((-t * mean p ω : ℝ) : ℂ) * I) := by
  unfold overlap
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Exact orthogonalization requires at least π/2 units of elapsed
time times the standard deviation of the phase generator. -/
theorem mandelstam_tamm (p ω : ι → ℝ) (t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1) (ht : 0 ≤ t)
    (hz : overlap p ω t = 0) :
    Real.pi / 2 ≤ t * Real.sqrt (variance p ω) := by
  have hzero : (∑ j, p j * Real.cos (t * (ω j - mean p ω))) = 0 := by
    have h := congrArg Complex.re (mean_center_overlap p ω t)
    rw [hz, zero_mul, Complex.zero_re] at h
    simpa only [overlap, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, exp_re] using h
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    mul_le_mul_of_nonneg_left (cosine_support (t * (ω j - mean p ω))) (hp j))
  rw [hzero] at hs
  have he :
      (∑ j, p j * (Real.pi / 4 - (t * (ω j - mean p ω)) ^ 2 / Real.pi)) =
        Real.pi / 4 - (t ^ 2 / Real.pi) * variance p ω := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hn, one_mul, variance, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, div_mul_eq_mul_div, sub_nonpos, le_div_iff₀ Real.pi_pos] at hs
  have hsq := Real.sq_sqrt (variance_nonneg p ω hp)
  have hprod : (t * Real.sqrt (variance p ω)) ^ 2 = t ^ 2 * variance p ω := by
    rw [mul_pow, hsq]
  have hpos : 0 ≤ t * Real.sqrt (variance p ω) := by positivity
  nlinarith [sq_nonneg (t * Real.sqrt (variance p ω) - Real.pi / 2),
    mul_nonneg hpos (show 0 ≤ Real.pi / 2 by positivity)]

end

end C19SpeedLimit
