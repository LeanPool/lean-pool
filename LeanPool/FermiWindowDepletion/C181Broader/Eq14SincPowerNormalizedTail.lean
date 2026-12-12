/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14SincPowerCollarBases
import LeanPool.C182DirectionalRank.C182Rank.TransverseSinc
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-! # Eq14 Sinc Power Normalized Tail -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace C181Broader

private theorem eq14_real_sinc_sq_integrable : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
  have hc : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h := C182Rank.sincWindow_sq_integrable (a := (2 * Real.pi)⁻¹) (inv_pos.mpr hc)
  simpa only [C182Rank.sincWindow, mul_inv_cancel₀ hc.ne', one_mul] using h

/-- One-dimensional dimensionless positive sinc power used by the native
confinement window. Its first retained order is two, not zero. -/
@[expose] def eq14SincWindowPower (n : ℕ) (x : ℝ) : ℝ := Real.sinc x ^ (2 * n + 2)

private theorem eq14_sinc_power_nonneg (n : ℕ) (x : ℝ) : 0 ≤ eq14SincWindowPower n x := by
  unfold eq14SincWindowPower
  rw [← Nat.mul_succ, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

/-- Exact positive even powers are integrable under the original Plancherel
majorant, with no extra tail integrability assumption. -/
theorem eq14_sinc_power_integrable (n : ℕ) : Integrable (eq14SincWindowPower n) := by
  refine eq14_real_sinc_sq_integrable.mono_nonneg
    (Real.continuous_sinc.pow (2 * n + 2)).aestronglyMeasurable
    (Eventually.of_forall (eq14_sinc_power_nonneg n)) ?_
  apply Eventually.of_forall
  intro x
  have h := eq14_sinc_exterior_even_power_bound (a := 0) (ρ := 1)
    (fun y _ => Real.abs_sinc_le_one y) n (abs_nonneg x)
  simpa only [eq14SincWindowPower, one_pow, one_mul] using h

/-- Actual normalized exterior mass of the positive window has a strict
geometric bound, for every positive dimensionless collar. The constants are
independent of the power n, and the integral in the denominator is positive. -/
theorem eq14_sinc_power_normalized_tail {a : ℝ} (ha : 0 < a) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      0 < (∫ x, eq14SincWindowPower n x) ∧
      (∫ x in {x : ℝ | a ≤ |x|}, eq14SincWindowPower n x) /
          (∫ x, eq14SincWindowPower n x) ≤ C * ρ^(2 * n) := by
  obtain ⟨s, q, r, hs, hsq, hq₁, hr, hOut, hCore⟩ := eq14_sinc_core_exterior_bases ha
  let S := ∫ x : ℝ, Real.sinc x^2
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hq : 0 < q := hs.trans hsq
  have hr2 : 0 < 2 * r := mul_pos two_pos hr
  refine ⟨S / (2 * r * q^2), s / q, div_nonneg hS (mul_nonneg hr2.le (sq_nonneg _)),
    div_pos hs hq, (div_lt_iff₀ hq).2 (by simpa only [one_mul] using hsq), ?_⟩
  intro n
  let f := eq14SincWindowPower n
  let D : Set ℝ := {x | a ≤ |x|}
  let Z := ∫ x, f x
  let L := (2 * r) * q^(2 * n + 2)
  let B := s^(2 * n) * S
  have hL₀ : 0 < L := mul_pos hr2 (pow_pos hq _)
  have hFi : Integrable f := eq14_sinc_power_integrable n
  have hf₀ : 0 ≤ᵐ[volume] f := Eventually.of_forall (eq14_sinc_power_nonneg n)
  have hL : L ≤ Z := by
    calc
      _ = ∫ _ in Icc (-r) r, q^(2 * n + 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hr])]
        change (2 * r) * q^(2 * n + 2) = (r - -r) * q^(2 * n + 2)
        ring
      _ ≤ ∫ x in Icc (-r) r, f x := by
        apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          hFi.integrableOn measurableSet_Icc
        intro x hx
        exact pow_le_pow_left₀ hq.le (hCore x hx) _
      _ ≤ _ := setIntegral_le_integral hFi hf₀
  have hBd : (∫ x in D, f x) ≤ B := by
    have hDi : MeasurableSet D := measurableSet_le measurable_const continuous_abs.measurable
    have hSq := eq14_real_sinc_sq_integrable.const_mul (s^(2 * n))
    calc
      _ ≤ ∫ x in D, s^(2 * n) * Real.sinc x ^ 2 := by
        apply setIntegral_mono_on hFi.integrableOn hSq.integrableOn hDi
        intro x hx
        exact eq14_sinc_exterior_even_power_bound hOut n hx
      _ ≤ ∫ x : ℝ, s^(2 * n) * Real.sinc x^2 := setIntegral_le_integral hSq
        (Eventually.of_forall fun _ => mul_nonneg (pow_nonneg hs.le _) (sq_nonneg _))
      _ = _ := integral_const_mul _ _
  have hZ₀ : 0 < Z := hL₀.trans_le hL
  have hB₀ : 0 ≤ B := mul_nonneg (pow_nonneg hs.le _) hS
  refine ⟨hZ₀, ?_⟩
  change (∫ x in D, f x) / Z ≤ S / (2 * r * q^2) * (s / q)^(2 * n)
  calc
    _ ≤ B / Z := (div_le_div_iff_of_pos_right hZ₀).2 hBd
    _ ≤ B / L := div_le_div_of_nonneg_left hB₀ hL₀ hL
    _ = _ := by
      change (s^(2 * n) * S) / ((2 * r) * q^(2 * n + 2)) = _
      rw [pow_add, div_pow]
      field_simp [hr.ne', hq.ne']

end C181Broader
