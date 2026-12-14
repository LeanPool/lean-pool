/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! A moment estimate from exponential probability bounds at integer multiples of a scale. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

private theorem coverMass_rpow_le_tail_series {Ω : Type*} (X : Ω → ℝ≥0∞) (ω : Ω)
    (hω : X ω ≠ ⊤) {B d : ℝ} (hB : 0 < B) (hd : 0 ≤ d) :
    X ω ^ d ≤ ENNReal.ofReal (B ^ d) * (1 + ∑' j : ℕ,
      {z | ENNReal.ofReal (B * ((j : ℝ) + 1)) < X z}.indicator
        (fun _ => ENNReal.ofReal (((j : ℝ) + 2) ^ d)) ω) := by
  classical
  by_cases h : X ω ≤ ENNReal.ofReal B
  · rw [← ENNReal.ofReal_rpow_of_pos hB]
    calc
      X ω ^ d ≤ ENNReal.ofReal B ^ d := ENNReal.rpow_le_rpow h hd
      _ = ENNReal.ofReal B ^ d * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right le_self_add _
  · have hex : ∃ n : ℕ, X ω ≤ ENNReal.ofReal (B * ((n : ℝ) + 2)) := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((X ω).toReal / B)
      refine ⟨n, ?_⟩
      rw [← ENNReal.ofReal_toReal hω]
      apply ENNReal.ofReal_le_ofReal
      have h := (div_lt_iff₀ hB).mp hn
      linarith only [h, show 0 < B * 2 by positivity]
    let n := Nat.find hex
    have hu := Nat.find_spec hex
    change X ω ≤ ENNReal.ofReal (B * ((n : ℝ) + 2)) at hu
    have hl : ENNReal.ofReal (B * ((n : ℝ) + 1)) < X ω := by
      cases hn : n with
      | zero => simpa [hn] using lt_of_not_ge h
      | succ k =>
        have hk : k < Nat.find hex := by change k < n; rw [hn]; exact Nat.lt_succ_self k
        simpa only [hn, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
          lt_of_not_ge (Nat.find_min hex hk)
    let f (j : ℕ) := {z | ENNReal.ofReal (B * ((j : ℝ) + 1)) < X z}.indicator
      (fun _ => ENNReal.ofReal (((j : ℝ) + 2) ^ d))
    have hf : f n ω = ENNReal.ofReal (((n : ℝ) + 2) ^ d) := indicator_of_mem (s :=
      {z | ENNReal.ofReal (B * ((n : ℝ) + 1)) < X z}) hl _
    calc
      X ω ^ d ≤ ENNReal.ofReal (B * ((n : ℝ) + 2)) ^ d := ENNReal.rpow_le_rpow hu hd
      _ = ENNReal.ofReal (B ^ d) * f n ω := by
        rw [hf, ENNReal.ofReal_rpow_of_pos (show 0 < B * ((n : ℝ) + 2) by positivity),
          Real.mul_rpow hB.le (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
      _ ≤ _ := mul_le_mul_right ((le_tsum (f := fun j => f j ω) n).trans le_add_self) _

/-- Exponential bounds at the thresholds `B * (n + 1)` bound the `d`th moment by a
constant depending only on `d`, times `B ^ d`. -/
theorem coverMass_lintegral_rpow_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Ω → ℝ≥0∞}, Measurable X → (∀ ω, X ω ≠ ⊤) →
      ∀ {B : ℝ}, 0 < B →
      (∀ j : ℕ, P {ω | ENNReal.ofReal (B * ((j : ℝ) + 1)) < X ω} ≤
        ENNReal.ofReal (Real.exp (-((j : ℝ) + 1)))) →
      (∫⁻ ω, X ω ^ d ∂P) ≤ ENNReal.ofReal (C * B ^ d) := by
  let b (j : ℕ) := ((j : ℝ) + 2) ^ d * Real.exp (-((j : ℝ) + 1))
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hs : Summable b := by
    let p := ⌈d⌉₊
    have hshift := ((summable_nat_add_iff 2).2
      (Real.summable_pow_mul_exp_neg_nat_mul p (show (0 : ℝ) < 1 by norm_num))).mul_right (Real.exp
      1)
    apply hshift.of_nonneg_of_le hb
    intro j
    have he : Real.exp (-((j : ℝ) + 2)) * Real.exp 1 = Real.exp (-((j : ℝ) + 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [Nat.cast_add, Nat.cast_ofNat, neg_mul, one_mul, mul_assoc, he]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) j])
        (Nat.le_ceil d)
  refine ⟨1 + ∑' j, b j, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hb), ?_⟩
  intro X hX hfin B hB htail
  let E (j : ℕ) := {ω | ENNReal.ofReal (B * ((j : ℝ) + 1)) < X ω}
  let f (j : ℕ) := (E j).indicator (fun _ => ENNReal.ofReal (((j : ℝ) + 2) ^ d))
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const hX
  have hf (j : ℕ) : Measurable (f j) := measurable_const.indicator (hE j)
  calc
    (∫⁻ ω, X ω ^ d ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (B ^ d) * (1 + ∑' j, f j ω) ∂P :=
      lintegral_mono fun ω => coverMass_rpow_le_tail_series X ω (hfin ω) hB hd
    _ = ENNReal.ofReal (B ^ d) * (1 + ∑' j, ∫⁻ ω, f j ω ∂P) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        lintegral_tsum (fun j => (hf j).aemeasurable)]
      simp only [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (B ^ d) * (1 + ∑' j, ENNReal.ofReal (b j)) := by
      refine mul_le_mul_right (add_le_add_right (tsum_le_tsum fun j => ?_) 1) _
      rw [show (∫⁻ ω, f j ω ∂P) = ENNReal.ofReal (((j : ℝ) + 2) ^ d) * P (E j) from
        lintegral_indicator_const (hE j) _, show b j = _ from rfl, ENNReal.ofReal_mul (by
        positivity)]
      exact mul_le_mul_right (htail j) _
    _ = ENNReal.ofReal ((1 + ∑' j, b j) * B ^ d) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hb hs, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (tsum_nonneg hb), mul_comm, ← ENNReal.ofReal_mul (by
        positivity)]

end FPPCurvature
