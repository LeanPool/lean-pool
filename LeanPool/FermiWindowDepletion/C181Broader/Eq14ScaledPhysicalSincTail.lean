/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14SincPowerNormalizedTail
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Scaled Physical Sinc Tail -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

/-- Positive normalized physical 1D sinc-power window, of inverse length lambda. -/
@[expose] def eq14ScaledSincWeight (lambda : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (lambda / ∫ y, eq14SincWindowPower n y) * eq14SincWindowPower n (lambda * x)

private theorem eq14_scaled_sinc_original_mass_pos (n : ℕ) :
    0 < ∫ x, eq14SincWindowPower n x := by
  obtain ⟨C, ρ, hC, hρ, hρ₁, hN⟩ := eq14_sinc_power_normalized_tail (a := 1) zero_lt_one
  exact (hN n).1

private theorem eq14_scaled_sinc_even_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ eq14SincWindowPower n x := by
  unfold eq14SincWindowPower
  rw [← Nat.mul_succ, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

/-- Exact mass-one normalization after physical dilation, with
integrability and pointwise nonnegativity on original Haar. -/
theorem eq14_scaled_sinc_weight_mass {lambda : ℝ} (hlambda : 0 < lambda) (n : ℕ) :
    Integrable (eq14ScaledSincWeight lambda n) ∧ (∀ x, 0 ≤ eq14ScaledSincWeight lambda n x) ∧
      (∫ x, eq14ScaledSincWeight lambda n x) = 1 := by
  let Z := ∫ x, eq14SincWindowPower n x
  have hZ : 0 < Z := eq14_scaled_sinc_original_mass_pos n
  refine ⟨((eq14_sinc_power_integrable n).comp_mul_left' hlambda.ne').const_mul (lambda / Z), ?_,
    ?_⟩
  · intro x
    exact mul_nonneg (div_nonneg hlambda.le hZ.le) (eq14_scaled_sinc_even_nonneg n _)
  · change (∫ x, (lambda / Z) * eq14SincWindowPower n (lambda * x)) = 1
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hlambda),
      smul_eq_mul]
    change (lambda / Z) * (lambda⁻¹ * Z) = 1
    field_simp [hlambda.ne', hZ.ne']

/-- Exact substitution on the physical tail. Both integration and
normalization use Haar; the collar threshold is multiplied by lambda. -/
theorem eq14_scaled_sinc_weight_tail {lambda : ℝ} (hlambda : 0 < lambda) (n : ℕ) (a : ℝ) :
    (∫ x in {x : ℝ | a ≤ |x|}, eq14ScaledSincWeight lambda n x) =
      (∫ y in {y : ℝ | lambda * a ≤ |y|}, eq14SincWindowPower n y) /
        (∫ y, eq14SincWindowPower n y) := by
  let S : Set ℝ := {x | a ≤ |x|}
  let T : Set ℝ := {y | lambda * a ≤ |y|}
  let Z := ∫ y, eq14SincWindowPower n y
  have hZ : 0 < Z := eq14_scaled_sinc_original_mass_pos n
  have hSet : lambda • S = T := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hlambda.ne']
    change a ≤ |lambda⁻¹ * y| ↔ lambda * a ≤ |y|
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlambda), mul_comm lambda⁻¹, ← div_eq_mul_inv]
    simpa only [mul_comm a lambda] using (le_div_iff₀ hlambda : a ≤ |y|/lambda ↔ a * lambda ≤ |y|)
  change (∫ x in S, (lambda / Z) * eq14SincWindowPower n (lambda * x)) = (∫ y in T,
    eq14SincWindowPower n y) / Z
  rw [integral_const_mul]
  have hScale := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
    (eq14SincWindowPower n) S hlambda
  rw [hSet, Module.finrank_self, pow_one, smul_eq_mul] at hScale
  simp only [smul_eq_mul] at hScale
  rw [hScale]
  field_simp [hlambda.ne', hZ.ne']

/-- The inverse spatial scale with fixed physical cycle padding b and
even power 2⌊R⌋+2. -/
@[expose] def eq14SincPhysicalScale (b R : ℝ) : ℝ :=
  2 * Real.pi * (b / ((2 * ⌊R⌋₊ + 2 : ℕ) : ℝ))

/-- A physical collar of width δR maps into a single fixed positive
dimensionless outside region, uniformly at every real R≥1. -/
theorem eq14_sinc_real_radius_collar_argument {b δ R : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hR : 1 ≤ R) :
    0 < eq14SincPhysicalScale b R ∧
      Real.pi * b * δ / 2 ≤ eq14SincPhysicalScale b R * (δ * R) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hn := Nat.floor_le hR₀.le
  have hm : (0 : ℝ) < ((2*⌊R⌋₊+2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2*⌊R⌋₊+2)
  constructor
  · unfold eq14SincPhysicalScale
    positivity
  · unfold eq14SincPhysicalScale
    rw [← mul_div_assoc]
    have hden : (((2*⌊R⌋₊+2 : ℕ) : ℝ)) ≤ 4 * R := by
      push_cast
      linarith only [hn, hR]
    have hF : (Real.pi * b * δ / 2) * ((2*⌊R⌋₊+2 : ℕ) : ℝ) ≤
        (Real.pi * b * δ / 2) * (4 * R) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    convert hF using 1
    ring

/-- Uniform genuine scaled positive window leakage for every real R≥1.
The geometric rate uses exactly the native integer power schedule. -/
theorem eq14_scaled_sinc_real_radius_tail {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ {R : ℝ}, 1 ≤ R →
      (∫ x in {x : ℝ | δ * R ≤ |x|},
        eq14ScaledSincWeight (eq14SincPhysicalScale b R) ⌊R⌋₊ x) ≤ C * ρ^(2*⌊R⌋₊) := by
  let a := Real.pi * b * δ / 2
  have ha : 0 < a := by
    dsimp [a]
    positivity
  obtain ⟨C, ρ, hC, hρ, hρ₁, hT⟩ := eq14_sinc_power_normalized_tail (a := a) ha
  refine ⟨C, ρ, hC, hρ, hρ₁, ?_⟩
  intro R hR
  obtain ⟨hlambda, hBound⟩ := eq14_sinc_real_radius_collar_argument hb hδ hR
  let n : ℕ := ⌊R⌋₊
  rw [eq14_scaled_sinc_weight_tail hlambda]
  have hIn : {y : ℝ | eq14SincPhysicalScale b R * (δ * R) ≤ |y|} ⊆ {y : ℝ | a ≤ |y|} :=
    fun y hy => hBound.trans hy
  have hSet := setIntegral_mono_set (eq14_sinc_power_integrable n).integrableOn
    (Eventually.of_forall (eq14_scaled_sinc_even_nonneg n)) (Eventually.of_forall hIn)
  exact ((div_le_div_iff_of_pos_right (hT n).1).2 hSet).trans (hT n).2

end C181Broader
