/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BackwardHermiteTransport
public import LeanPool.C187.C187GaussianDerivativeBound
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Hermite Gaussian derivatives -/

@[expose] public section

open Polynomial MeasureTheory

namespace C187.PassB

noncomputable section

/-- Normalized Gaussian of variance `s` rather than the pair variance `2*s`. -/
def singleMehlerDensity (s z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (2 * s)) / (Real.sqrt s * Real.sqrt (2 * Real.pi))

theorem singleMehlerDensity_eq_density {s : ℝ} (hs : 0 < s) :
    singleMehlerDensity s = Mehler.density (s/2) := by
  funext z
  unfold singleMehlerDensity Mehler.density
  rw [show 4 * (s / 2) = 2 * s by ring, Real.sqrt_div hs.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [Real.sqrt_ne_zero'.mpr hs, Real.sqrt_ne_zero'.mpr Real.pi_pos,
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem hasDerivAt_mehlerHermiteValue (n : ℕ) (x : ℝ) :
    HasDerivAt (mehlerHermiteValue n)
      (x * mehlerHermiteValue n x - mehlerHermiteValue (n + 1) x) x := by
  have h := ((hermite n).hasDerivAt_aeval x)
  have he : (hermite n).derivative = X * hermite n - hermite (n+1) := by
    rw [hermite_succ]
    ring
  rw [he] at h
  unfold mehlerHermiteValue
  simpa only [map_sub, map_mul, aeval_X] using h

private theorem hasDerivAt_singleMehlerDensity {s : ℝ} (x : ℝ) :
    HasDerivAt (singleMehlerDensity s) ((-x / s) * singleMehlerDensity s x) x := by
  unfold singleMehlerDensity
  have h := (((hasDerivAt_id x).pow 2).neg.div_const (2 * s)).exp.div_const
    (Real.sqrt s * Real.sqrt (2 * Real.pi))
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      mul_one] at h
  convert h using 1
  ring

/-- Rodrigues' formula for the physical one-particle Gaussian. -/
theorem iteratedDeriv_singleMehlerDensity_eq_hermite (n : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    iteratedDeriv n (singleMehlerDensity s) z =
      (-(Real.sqrt s)⁻¹) ^ n * mehlerHermiteValue n (z / Real.sqrt s) * singleMehlerDensity s
          z := by
  let σ := Real.sqrt s
  have hσ : 0 < σ := Real.sqrt_pos.2 hs
  have hsq : σ ^ 2 = s := Real.sq_sqrt hs.le
  induction n generalizing z with
  | zero => simp [mehlerHermiteValue]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    rw [show iteratedDeriv n (singleMehlerDensity s) = _ from funext ih]
    let P (u : ℝ) := mehlerHermiteValue n (u / σ)
    have hP : HasDerivAt P
        (((z / σ) * P z - mehlerHermiteValue (n + 1) (z / σ)) * σ⁻¹) z := by
      unfold P
      have h := (hasDerivAt_mehlerHermiteValue n (z / σ)).comp z ((hasDerivAt_id z).div_const σ)
      simp only [one_div] at h
      exact h
    have h := (hP.const_mul ((-σ⁻¹) ^ n)).mul (hasDerivAt_singleMehlerDensity (s := s) z)
    change deriv ((fun u => (-σ⁻¹) ^ n * P u) * singleMehlerDensity s) z = _
    rw [h.deriv, pow_succ]
    have hzs : z / s = z / σ * σ⁻¹ := by rw [← hsq, pow_two]; ring
    simp only [neg_div, hzs]
    ring

theorem smooth_density (s : ℝ) : ContDiff ℝ ⊤ (Mehler.density s) := by
  unfold Mehler.density
  fun_prop

theorem integrable_iteratedDeriv_density (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (iteratedDeriv n (Mehler.density s)) := by
  obtain ⟨C, hC, hbound⟩ := gaussian_density_iteratedDeriv_bound n
  have hGauss : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (8 * s))) := by
    convert integrable_exp_neg_mul_sq (show 0 < 1 / (8 * s) by positivity) using 1
    ext x
    congr 1
    ring
  refine (hGauss.const_mul (C / (Real.sqrt s) ^ (n + 1))).mono'
    (((smooth_density s).continuous_iteratedDeriv n le_top).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound s hs x

theorem exists_bound_iteratedDeriv_density (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |iteratedDeriv n (Mehler.density s) z| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := gaussian_density_iteratedDeriv_bound n
  have hc : 0 ≤ C / (Real.sqrt s) ^ (n + 1) := by positivity
  refine ⟨_, hc, fun z => (hbound s hs z).trans (mul_le_of_le_one_right hc ?_)⟩
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

end

end C187.PassB
