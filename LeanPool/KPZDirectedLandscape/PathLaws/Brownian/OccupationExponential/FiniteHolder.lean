/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Finite Hölder and exponential algebra for the pair extension in [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The extended exponential takes a finite sum of nonnegative
occupations to a product, including infinite occupations, as used in
[BI-4.2]. -/
theorem exp_occupation_finsetSum {ι : Type*} (s : Finset ι)
    (α : ℝ≥0∞) (O : ι → ℝ≥0∞) :
    EReal.exp ((α * ∑ i ∈ s, O i).toEReal) =
      ∏ i ∈ s, EReal.exp ((α * O i).toEReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mul_zero, EReal.coe_ennreal_zero, EReal.exp_zero,
      Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, mul_add, EReal.coe_ennreal_add, EReal.exp_add,
      ih, Finset.prod_insert hi]

/-- Integer powers multiply the coefficient of a nonnegative extended
exponential. This is the equal-exponent Hölder step in [BI-4.2]. -/
theorem exp_occupation_pow (α O : ℝ≥0∞) (n : ℕ) :
    EReal.exp ((α * O).toEReal) ^ n = EReal.exp ((((n : ℝ≥0∞) * α) * O).toEReal) := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, EReal.coe_ennreal_zero, EReal.exp_zero]
  | succ n ih =>
    rw [pow_succ, ih]
    rw [show (((n + 1 : ℕ) : ℝ≥0∞) * α) * O = ((n : ℝ≥0∞) * α) * O + α * O by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul]]
    rw [EReal.coe_ennreal_add, EReal.exp_add]

/-- Finite Hölder bounds a product by a common bound on the moments of
order the number of factors. No independence is assumed, as required for
overlapping coordinate pairs in [BI-4.2]. -/
theorem lintegral_finsetProd_le_common_moment
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ s, AEMeasurable (F i) P) (C : ℝ≥0∞)
    (hb : ∀ i ∈ s, (∫⁻ ω, F i ω ^ s.card ∂P) ≤ C) :
    (∫⁻ ω, ∏ i ∈ s, F i ω ∂P) ≤ C := by
  have hn : s.card ≠ 0 := hs.card_pos.ne'
  have hp : ∑ i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hn)
  have hh := ENNReal.lintegral_prod_norm_pow_le s
    (f := fun i ω => F i ω ^ s.card) (fun i hi => (hF i hi).pow_const s.card)
    hp (fun _ _ => by positivity)
  simp only [ENNReal.pow_rpow_inv_natCast hn] at hh
  calc
    _ ≤ ∏ i ∈ s, (∫⁻ ω, F i ω ^ s.card ∂P) ^ (s.card : ℝ)⁻¹ := hh
    _ ≤ ∏ _i ∈ s, C ^ (s.card : ℝ)⁻¹ :=
      Finset.prod_le_prod fun i hi => ENNReal.rpow_le_rpow (hb i hi) (by positivity)
    _ = C := by rw [Finset.prod_const, ENNReal.rpow_inv_natCast_pow hn]

end PathLaws.OccupationExponential
