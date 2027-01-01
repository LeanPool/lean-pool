/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153PhysicalAmplitude

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! # Dominant exponent and exact variance jet of the C153 physical witness -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Topology
open Filter Asymptotics

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The printed common physical drift in D.4. -/
def drift (s : ℝ≥0) : ℝ := Real.pi / 2 + 2 * attemptRate s * familyU s

/-- Same variance rate V as D.4, using its algebraically equivalent
Bernoulli parameter u = hM/(h+M)². -/
def varianceRate (s : ℝ≥0) : ℝ :=
  Real.pi / 4 + 4 * attemptRate s * familyU s * (1 - 2 * familyU s)

/-- The quadratic coefficient of the joint leading exponent after centering. -/
def leadCoeff₂ (s : ℝ≥0) (z : ℂ) : ℂ :=
  -(Real.pi : ℂ) / (2 * (slowRoot z + 1) ^ 2) + (attemptRate s * familyU s : ℂ) -
  4 * (attemptRate s : ℂ) * (familyU s : ℂ) ^ 2 * (z + 1) ^ 2 /
    (fastRoot (familyP s) z + 1) ^ 2

private theorem root₂_identity {d w : ℂ} (h : w ^ 2 = 1 + d) (hw : w + 1 ≠ 0) :
    w - 1 = d / 2 - d ^ 2 / (2 * (w + 1) ^ 2) := by
  have hd : d = (w - 1) * (w + 1) := by linear_combination -h
  rw [hd]
  field_simp [hw]
  ring

/-- An exact second-order identity for the physical dominant exponent,
proved by rationalizing both roots, not by assuming a Taylor expansion. -/
theorem jointLead_quadratic (s : ℝ≥0) {z : ℂ} (hs : slowRoot z + 1 ≠ 0)
    (hf : fastRoot (familyP s) z + 1 ≠ 0) :
    jointLead s z = (drift s : ℂ) * (z - 1) + (z - 1) ^ 2 * leadCoeff₂ s z := by
  have hz : slowRoot z ^ 2 = 1 + (z - 1) := by rw [slowRoot_sq]; ring
  have hf' : fastRoot (familyP s) z ^ 2 = 1 + 4 * (familyU s : ℂ) * (z ^ 2 - 1) := by
    simpa only [familyU, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      using fastRoot_sq (familyP s) z
  have hfs : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  unfold jointLead slowLead fastLead leadCoeff₂ drift
  rw [root₂_identity hz hs, root₂_identity hf' hf, hfs]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem leadCoeff₂_continuousAt_one (s : ℝ≥0) : ContinuousAt (leadCoeff₂ s) 1 := by
  have hslow : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) * (slowRoot z + 1) ^ 2) 1 :=
    continuousAt_const.mul ((slowRoot_continuousAt_one.add continuousAt_const).pow 2)
  have hfast : ContinuousAt (fun z : ℂ ↦ (fastRoot (familyP s) z + 1) ^ 2) 1 :=
    ((fastRoot_continuousAt_one _).add continuousAt_const).pow 2
  have hpos : ContinuousAt (fun z : ℂ ↦ (z + 1) ^ 2) 1 := by fun_prop
  unfold leadCoeff₂
  exact ((continuousAt_const.div hslow (by norm_num)).add continuousAt_const).sub
    ((continuousAt_const.mul hpos).div hfast (by norm_num))

theorem leadCoeff₂_one (s : ℝ≥0) :
    leadCoeff₂ s 1 = (varianceRate s : ℂ) / 2 - (drift s : ℂ) / 2 := by
  simp [leadCoeff₂, varianceRate, drift]
  ring

theorem exp_div_linear_jet :
    Tendsto (fun x : ℂ ↦ (Complex.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Complex.hasDerivAt_exp (0 : ℂ)).tendsto_slope
  rw [Complex.exp_zero] at h
  exact h.congr (fun x ↦ by rw [slope_def_field, sub_zero, Complex.exp_zero])

theorem exp_div_quadratic_jet :
    Tendsto (fun x : ℂ ↦ (Complex.exp x - 1 - x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h := Complex.exp_sub_sum_range_succ_isLittleO_pow 2
  have h' : (fun x : ℂ ↦ Complex.exp x - 1 - x - x ^ 2 / 2) =o[𝓝 0] (· ^ 2) := by
    convert h using 1
    funext x
    norm_num [Finset.sum_range_succ]
    ring
  have hd := h'.tendsto_div_nhds_zero
  have hd' := hd.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hh := hd'.add (tendsto_const_nhds (x := (1 / 2 : ℂ)))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with x hx
  have hx₀ : x ≠ 0 := hx
  field_simp [hx₀]
  ring

/-- The exact centered second jet of the dominant physical exponent, before
restricting x to imaginary Fourier angles. Its coefficient is V/2. -/
theorem jointLead_centered_jet (s : ℝ≥0) :
    Tendsto (fun x : ℂ ↦
      (jointLead s (Complex.exp x) - (drift s : ℂ) * x) / x ^ 2)
      (𝓝[≠] 0) (𝓝 ((varianceRate s : ℂ) / 2)) := by
  have hx : Tendsto Complex.exp (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa only [Complex.exp_zero] using
      (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hq := (leadCoeff₂_continuousAt_one s).tendsto.comp hx
  rw [leadCoeff₂_one] at hq
  have he := (exp_div_quadratic_jet.const_mul (drift s : ℂ)).add
    (exp_div_linear_jet.pow 2 |>.mul hq)
  have he' : (drift s : ℂ) * (1 / 2) + (1 : ℂ) ^ 2 *
      ((varianceRate s : ℂ) / 2 - (drift s : ℂ) / 2) = (varianceRate s : ℂ) / 2 := by ring
  rw [he'] at he
  have hfast := (fastRoot_continuousAt_one (familyP s)).add
    (continuousAt_const (y := (1 : ℂ)))
  have hfast' : ∀ᶠ z in 𝓝 1, fastRoot (familyP s) z + 1 ≠ 0 :=
    hfast.eventually_ne (y := 0) (by norm_num)
  apply he.congr'
  filter_upwards [hx.eventually (spectral_domain_eventually (familyP s)), hx.eventually hfast',
    self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with x h₁ h₂ h₃
  have h₃' : x ≠ 0 := h₃
  rw [jointLead_quadratic s h₁.2.1 h₂]
  dsimp only [Function.comp_apply]
  field_simp [h₃']
  ring

/-- The quoted variance rate is strictly positive on the intended family. -/
theorem varianceRate_pos {s : ℝ≥0} (hs : 0 < s) : 0 < varianceRate s := by
  have hp₀ : 0 ≤ familyP s := by rw [familyP_eq hs]; positivity
  have hp₁ : familyP s ≤ 1 := by
    rw [familyP_eq hs]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hu₀ : 0 ≤ familyU s := mul_nonneg hp₀ (sub_nonneg.mpr hp₁)
  have hu₁ : 0 ≤ 1 - 2 * familyU s := by
    unfold familyU
    nlinarith [sq_nonneg (familyP s - 1 / 2)]
  have ha : 0 ≤ attemptRate s := by unfold attemptRate; positivity
  unfold varianceRate
  exact add_pos_of_pos_of_nonneg (div_pos Real.pi_pos (by norm_num))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hu₀) hu₁)

/-- The actual D.9 coefficient is positive throughout s≥6. -/
theorem varianceDefect_pos {s : ℝ≥0} (hs : 6 ≤ s) : 0 < varianceDefect s := by
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ≥0) < 6).trans_le hs
  have hsr : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have hu : familyU s ≤ 1 / (s : ℝ) ^ 2 := familyU_le hs₀
  have hu₀ : 0 ≤ familyU s := by
    unfold familyU
    rw [familyP_eq hs₀]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))))
  have hu₁ : familyU s ≤ 1 / 36 :=
    hu.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith [sq_nonneg ((s : ℝ) - 6)]))
  have h₁ : 0 ≤ 1 - 4 * familyU s := by linarith
  have h₂ : 1 - 4 * familyU s ≤ 1 := by linarith
  have h₃ : 1 - Real.exp (-attemptRate s) ≤ 1 := by linarith [Real.exp_nonneg (-attemptRate s)]
  have h₄ : 2 * familyU s * (1 - 4 * familyU s) * (1 - Real.exp (-attemptRate s)) ≤ 1 / 18 := by
    calc
      _ ≤ 2 * familyU s * (1 - 4 * familyU s) * 1 :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ ≤ 2 * familyU s * 1 * 1 := by gcongr
      _ ≤ _ := by linarith
  have hπ : Real.exp (-2 * Real.pi) < 1 / 2 := by
    have hp : 2 < Real.exp (2 * Real.pi) := by
      linarith [Real.add_one_le_exp (2 * Real.pi), Real.pi_gt_three]
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
    exact (div_lt_div_iff_of_pos_left one_pos (Real.exp_pos _) (by norm_num)).mpr hp
  unfold varianceDefect
  linarith

end C153.SharpWitness
