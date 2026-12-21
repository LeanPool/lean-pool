/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Ring.Pow

/-! # The sum of the shape tails on dyadic scales -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Direction

/-- A stretched exponential bound on each dyadic scale also bounds the outer measure
of the union, with a radius-independent multiplicative constant. -/
theorem direction_measure_iUnion_dyadic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {C c σ R : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hσ : 0 < σ) (hR : 1 ≤ R)
    (E : ℕ → Set Ω)
    (hE : ∀ i, P (E i) ≤ ENNReal.ofReal (C * Real.exp (-(c * (R * 2 ^ i) ^ σ)))) :
    P (⋃ i, E i) ≤
      ENNReal.ofReal ((C / (1 - Real.exp (-(c * ((2 : ℝ) ^ σ - 1))))) *
        Real.exp (-(c * R ^ σ))) := by
  let b := (2 : ℝ) ^ σ
  let q := Real.exp (-(c * (b - 1)))
  let F := C * Real.exp (-(c * R ^ σ))
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hσ
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc (sub_pos.mpr hb)))
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hF : 0 ≤ F := mul_nonneg hC (Real.exp_nonneg _)
  have hqabs : |q| < 1 := by rwa [abs_of_nonneg hq₀]
  have hseries := (hasSum_geometric_of_norm_lt_one (show ‖q‖ < 1 by simpa only [Real.norm_eq_abs]
  using hqabs)).mul_left F
  have hpoint (i : ℕ) : Real.exp (-(c * (R * (2 : ℝ) ^ i) ^ σ)) ≤ Real.exp (-(c * R ^ σ)) * q ^ i :=
  by
    have hpow : 1 + (i : ℝ) * (b - 1) ≤ b ^ i := by
      simpa only [add_sub_cancel] using one_add_mul_le_pow (show -2 ≤ b - 1 by linarith) i
    have hRpow : 1 ≤ R ^ σ := Real.one_le_rpow hR hσ.le
    have harg : R ^ σ + (i : ℝ) * (b - 1) ≤ R ^ σ * b ^ i := by
      have hh := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hRpow)
      have hi : 0 ≤ (i : ℝ) * (b - 1) := mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hb).le
      calc
        _ ≤ R ^ σ + R ^ σ * ((i : ℝ) * (b - 1)) :=
          add_le_add_right (le_mul_of_one_le_left hi hRpow) _
        _ = R ^ σ * (1 + (i : ℝ) * (b - 1)) := by ring
        _ ≤ _ := hh
    rw [Real.mul_rpow (zero_le_one.trans hR) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (i : ℝ) σ, Real.rpow_mul_natCast (by norm_num)]
    change Real.exp (-(c * (R ^ σ * b ^ i))) ≤ _
    rw [show q ^ i = Real.exp (-(c * (b - 1)) * (i : ℝ)) by dsimp only [q]; rw [mul_comm (-(c * (b -
    1))) (i : ℝ), Real.exp_natCast_mul],
      ← Real.exp_add, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left harg hc.le
    linarith only [hh, show -(c * R ^ σ) + -(c * (b - 1)) * (i : ℝ) =
      -(c * (R ^ σ + (i : ℝ) * (b - 1))) by ring]
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (F * q ^ i) := by
      apply tsum_le_tsum
      intro i
      exact (hE i).trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [F]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpoint i) hC))
    _ = ENNReal.ofReal (∑' i : ℕ, F * q ^ i) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hF (pow_nonneg hq₀ _))
      hseries.summable).symm
    _ = _ := by
      rw [hseries.tsum_eq]
      congr 1
      dsimp only [F]
      ring

end FPPFluctuations.Direction
