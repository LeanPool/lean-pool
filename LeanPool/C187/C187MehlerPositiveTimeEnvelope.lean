/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoMehlerLongTime

/-! Positive-time derivative kernels share a fixed Gaussian envelope on
bounded displacement sets. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB
open Mehler

private lemma relativeHeat_add_le {s : ℝ} (hs : 0 < s) (r d : KatoPlane) :
    relativeHeat s (r + d) ≤ ENNReal.ofReal (2 * Real.exp
      ((d.1 ^ 2 + d.2 ^ 2) / (4 * s))) * relativeHeat (2 * s) r := by
  unfold relativeHeat
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  have hfactor : (4 * Real.pi * s)⁻¹ = 2 * (4 * Real.pi * (2 * s))⁻¹ := by field_simp
  rw [← hfactor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change -((r.1 + d.1) ^ 2 + (r.2 + d.2) ^ 2) / (4 * s) ≤
    (d.1 ^ 2 + d.2 ^ 2) / (4 * s) + -(r.1 ^ 2 + r.2 ^ 2) / (4 * (2 * s))
  have hsq :
      (r.1 ^ 2 + r.2 ^ 2) - 2 * (d.1 ^ 2 + d.2 ^ 2) ≤
        2 * ((r.1 + d.1) ^ 2 + (r.2 + d.2) ^ 2) := by
    nlinarith [sq_nonneg (r.1 + 2 * d.1), sq_nonneg (r.2 + 2 * d.2)]
  calc
    _ = (-2 * ((r.1 + d.1) ^ 2 + (r.2 + d.2) ^ 2)) / (8 * s) := by ring
    _ ≤ (2 * (d.1 ^ 2 + d.2 ^ 2) - (r.1 ^ 2 + r.2 ^ 2)) / (8 * s) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem mehler_mixed_derivative_compact_gaussian_envelope
    (k : ℕ) {ωx ωy ε : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hε : 0 < ε)
    (L : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (t : ℝ), ε ≤ t → ∀ (a p : KatoPlane), ‖a‖ ≤ L →
      ENNReal.ofReal |mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t)
        (mehlerCenter ωx ωy t a - p)| ≤ C * relativeHeat S (-p) := by
  obtain ⟨S, hS, A, hA, hAenv⟩ :=
    mehlerMixedGaussianDerivative_le_fixed_heat k hx hy hε
  let C := ENNReal.ofReal (2 * Real.exp ((2*L^2)/(4*S)))
  refine ⟨2*S, by positivity, A*C, ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top,
    fun t ht a p ha => ?_⟩
  let d := mehlerCenter ωx ωy t a
  have ht₀ : 0 ≤ t := hε.le.trans ht
  have hr (ω : ℝ) (hω : 0 ≤ ω) : drift ω t ≤ 1 := by
    unfold drift
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht₀)
  have hAbs (ω : ℝ) (hω : 0 ≤ ω) (x : ℝ) (h : |x| ≤ L) : |drift ω t * x| ≤ L := by
    have hPos : 0 ≤ drift ω t := Real.exp_nonneg _
    rw [abs_mul, abs_of_nonneg hPos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hr ω hω)).trans h
  have ha1 : |a.1| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le a).trans ha
  have ha2 : |a.2| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le a).trans ha
  have hd1 : |d.1| ≤ L := hAbs ωx hx.le a.1 ha1
  have hd2 : |d.2| ≤ L := hAbs ωy hy.le a.2 ha2
  have hSq : d.1^2 + d.2^2 ≤ 2*L^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hd2 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁, h₂]
  have hShift : relativeHeat S (d-p) ≤ C * relativeHeat (2*S) (-p) := by
    rw [show d-p = -p+d by abel]
    refine (relativeHeat_add_le hS (-p) d).trans ?_
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hSq (by positivity))) zero_le_two
  calc
    _ ≤ A * relativeHeat S (d-p) := hAenv t ht _
    _ ≤ A * (C * relativeHeat (2*S) (-p)) := mul_le_mul_right hShift A
    _ = _ := by rw [mul_assoc]

end C187.PassB
