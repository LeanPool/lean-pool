/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegMean.Tail

/-! Combining the positive and negative moment bounds and passing to real orders. -/

public section

open MeasureTheory
open scoped ENNReal

namespace FPPCurvature

/-- The two one-sided bounds give the absolute moment bound. -/
theorem positive_integral_abs_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (k : ℕ) {B C q : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq : 0 ≤ q)
    (hpos : (∫⁻ ω, ENNReal.ofReal ((max 0 (X ω)) ^ k) ∂P) ≤ ENNReal.ofReal (B * q ^ k))
    (hneg : (∫⁻ ω, ENNReal.ofReal ((max 0 (-(X ω))) ^ k) ∂P) ≤ ENNReal.ofReal (C * q ^ k)) :
    Integrable (fun ω => |X ω| ^ k) P ∧
      (∫ ω, |X ω| ^ k ∂P) ≤ (B + C) * q ^ k := by
  refine FPPLattice.regMean_integral_pow_le_of_lintegral (continuous_abs.measurable.comp hX) (fun _
    => abs_nonneg _) k
    (by positivity) ?_
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((max 0 (X ω)) ^ k) +
        ENNReal.ofReal ((max 0 (-(X ω))) ^ k) ∂P := by
      apply lintegral_mono
      intro ω
      simp only [Function.comp_apply]
      rcases le_total 0 (X ω) with h | h
      · rw [abs_of_nonneg h, max_eq_right h]
        exact le_self_add
      · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
        exact le_add_self
    _ ≤ _ := by
      rw [lintegral_add_left ((measurable_const.max hX).pow_const k).ennreal_ofReal,
        add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hpos hneg

/-- A natural moment of the normalized variable bounds every smaller nonnegative real moment. -/
theorem positive_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {l q B : ℝ}
    (hl : 0 ≤ l) (hq : 0 < q) {k : ℕ} (hk : l ≤ k)
    (hI : Integrable (fun ω => |X ω| ^ k) P)
    (hB : (∫ ω, |X ω| ^ k ∂P) ≤ B * q ^ k) :
    Integrable (fun ω => |X ω| ^ l) P ∧ (∫ ω, |X ω| ^ l ∂P) ≤ (1 + B) * q ^ l := by
  let R (ω : Ω) : ℝ := q ^ l + (q ^ l / q ^ k) * |X ω| ^ k
  have hR : Integrable R P := (integrable_const _).add (hI.const_mul _)
  have hc : 0 ≤ q ^ l / q ^ k := by positivity
  have hdom (ω : Ω) : |X ω| ^ l ≤ R ω := by
    change |X ω| ^ l ≤ q ^ l + (q ^ l / q ^ k) * |X ω| ^ k
    rcases le_total |X ω| q with h | h
    · exact (Real.rpow_le_rpow (abs_nonneg _) h hl).trans (le_add_of_nonneg_right (by positivity))
    · have hnorm : 1 ≤ |X ω| / q := (one_le_div hq).mpr h
      have hmon := Real.rpow_le_rpow_of_exponent_le hnorm hk
      rw [Real.div_rpow (abs_nonneg _) hq.le, Real.div_rpow (abs_nonneg _) hq.le,
        Real.rpow_natCast, Real.rpow_natCast] at hmon
      have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hq l)).mp hmon
      exact (hh.trans_eq (by ring)).trans (le_add_of_nonneg_left (Real.rpow_nonneg hq.le l))
  have hi : Integrable (fun ω => |X ω| ^ l) P := hR.mono'
    ((continuous_abs.measurable.comp hX).pow_const l).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hdom ω)
  refine ⟨hi, (integral_mono hi hR hdom).trans ?_⟩
  dsimp only [R]
  rw [integral_add (integrable_const _) (hI.const_mul _), integral_const, integral_const_mul,
    probReal_univ, one_smul]
  calc
    _ ≤ q ^ l + (q ^ l / q ^ k) * (B * q ^ k) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hB hc) _
    _ = _ := by field_simp

end FPPCurvature
