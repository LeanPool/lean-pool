/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Harmonic
public import LeanPool.C19Tunneling.Decay

/-! # Which scalar row the action supplies, and where a flat barrier fails -/

@[expose] public section
namespace Tunneling

noncomputable section

open scoped ComplexConjugate

/-- The coefficient is fixed by the C19 axial stencil and both bond endpoints. -/
def spatialTrace (R freqSq : ℝ) : ℝ := 2 + (361 / 12) * (1 - freqSq / R ^ 2)

theorem tangent_row {R freqSq : ℝ} {p a : Profile} {i : ℤ} (hR : R ≠ 0)
    (ha : a i = (R : ℂ)) (hm : tangentGrad p a i = (freqSq : ℂ) * p i) :
    weighted p a (i + 1) + weighted p a (i - 1) =
      (spatialTrace R freqSq : ℂ) * weighted p a i := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hw : weighted p a i = (R : ℂ) * p i := by simp [weighted, ha]
  unfold tangentGrad at hm
  rw [ha, Complex.normSq_ofReal, Complex.ofReal_mul, Complex.conj_ofReal] at hm
  unfold lineLap at hm
  unfold spatialTrace
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 2 hRc)
  rw [show (R : ℂ) ^ 2 * ((2 + (361 / 12) * (1 - (freqSq : ℂ) / (R : ℂ) ^ 2)) * weighted p a i) =
      (2 * (R : ℂ) ^ 2 + (361 / 12) * ((R : ℂ) ^ 2 - freqSq)) * weighted p a i by
    field_simp]
  rw [hw] at hm ⊢
  linear_combination -(361 / 12) * (R : ℂ) * hm

/-- Exact nonlinear row at the same site, retaining the local matter amplitude. -/
theorem nonlinear_row {R freqSq : ℝ} {p a : Profile} {i : ℤ} (hR : R ≠ 0)
    (ha : a i = (R : ℂ)) (hm : matterGrad p a i = (freqSq : ℂ) * p i) :
    weighted p a (i + 1) + weighted p a (i - 1) =
      (spatialTrace R (freqSq - Complex.normSq (p i)) : ℂ) * weighted p a i := by
  apply tangent_row hR ha
  unfold tangentGrad matterGrad at *
  push_cast at *
  linear_combination hm

theorem trace_gap {R freqSq : ℝ} (hR : R ≠ 0) (h : freqSq < R ^ 2) : 2 < spatialTrace R freqSq := by
  have hden : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hterm : 0 < 1 - freqSq / R ^ 2 := sub_pos.mpr ((div_lt_one hden).mpr h)
  unfold spatialTrace
  linarith [mul_pos (by norm_num : (0 : ℝ) < 361 / 12) hterm]

theorem bulk_phase_window {r R freqSq : ℝ} (hr : r ≠ 0) (hR : R ≠ 0)
    (h₁ : r ^ 2 < freqSq) (h₂ : freqSq < (1 + 48 / 361) * r ^ 2) (h₃ : freqSq < R ^ 2) :
    -2 < spatialTrace r freqSq ∧ spatialTrace r freqSq < 2 ∧ 2 < spatialTrace R freqSq := by
  have hden : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have l : 1 < freqSq / r ^ 2 := (one_lt_div hden).mpr h₁
  have u : freqSq / r ^ 2 < 1 + 48 / 361 := (div_lt_iff₀ hden).mpr h₂
  refine ⟨?_, ?_, trace_gap hR h₃⟩ <;> unfold spatialTrace <;> linarith

/-- A flat chi plateau cannot realize an exact nonzero weak-density,
single-frequency evanescent profile in the static axial sector. Five equal
chi sites supply the three independent regulator rows used in the test. -/
theorem no_flat_harmonic_barrier {p a : Profile} {freqSq R : ℝ} (i : ℤ)
    (profile : HarmonicProfile freqSq p a) (hR : R ≠ 0) (hgap : freqSq < R ^ 2)
    (flat : ∀ j, i - 2 ≤ j → j ≤ i + 2 → a j = (R : ℂ))
    (weak : ∀ j, i - 1 ≤ j → j ≤ i + 1 → 2 * Complex.normSq (p j) < freqSq) : p i = 0 := by
  have hchi j (hl : i - 1 ≤ j) (hu : j ≤ i + 1) :
      Complex.normSq (p j) * (freqSq - Complex.normSq (p j)) = -R ^ 2 * wellSlope (R ^ 2) := by
    apply plateau_load profile (flat j (by omega) (by omega))
    unfold lineLap
    rw [flat j (by omega) (by omega), flat (j + 1) (by omega) (by omega),
      flat (j - 1) (by omega) (by omega)]
    ring
  have heq j (hl : i - 1 ≤ j) (hu : j ≤ i + 1) : Complex.normSq (p j) = Complex.normSq (p i) := by
    apply load_injective (weak j hl hu) (weak i (by omega) (by omega))
    rw [hchi j hl hu, hchi i (by omega) (by omega)]
  have hnorm j (hl : i - 1 ≤ j) (hu : j ≤ i + 1) : ‖p j‖ = ‖p i‖ := by
    have e := heq j hl hu
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at e
    have hprod : (‖p j‖-‖p i‖) * (‖p j‖+‖p i‖) = 0 := by linear_combination e
    rcases mul_eq_zero.mp hprod with hd | hs
    · exact sub_eq_zero.mp hd
    · linarith [norm_nonneg (p j), norm_nonneg (p i)]
  have hw j (hl : i - 1 ≤ j) (hu : j ≤ i + 1) : ‖weighted p a j‖ = ‖weighted p a i‖ := by
    unfold weighted
    rw [norm_mul, norm_mul, hnorm j hl hu, flat j (by omega) (by omega),
      flat i (by omega) (by omega)]
  by_contra hn
  have hnonzero : 0 < ‖weighted p a i‖ := by
    apply norm_pos_iff.mpr
    unfold weighted
    rw [flat i (by omega) (by omega)]
    exact mul_ne_zero (by exact_mod_cast hR) hn
  have htrace : 2 < spatialTrace R (freqSq - Complex.normSq (p i)) :=
    trace_gap hR (by linarith [Complex.normSq_nonneg (p i)])
  have he := nonlinear_row hR (flat i (by omega) (by omega)) (profile i).1
  have htriangle := norm_add_le (weighted p a (i + 1)) (weighted p a (i - 1))
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith :
    0 < spatialTrace R (freqSq - Complex.normSq (p i))), hw (i + 1) (by omega) (by omega),
    hw (i - 1) (by omega) (by omega)] at htriangle
  nlinarith [mul_pos (sub_pos.mpr htrace) hnonzero]

end

end Tunneling
