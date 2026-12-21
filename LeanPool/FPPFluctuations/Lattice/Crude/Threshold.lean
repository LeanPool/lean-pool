/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A common random threshold for countably many exponentially rare failures. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace FPPLattice

private theorem crude_exp_series (B b : ℝ) (hB : 0 < B) (hb : 0 < b) :
    (∑' n : ℕ, ENNReal.ofReal (B * Real.exp (-b * n))) ≤
      ENNReal.ofReal (B / (1 - Real.exp (-b))) := by
  let q := Real.exp (-b)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have hp : 0 < q := Real.exp_pos _
  let a : ℕ → ℝ≥0 := fun n => ⟨B * q ^ n, by positivity⟩
  have ha : HasSum a ⟨B / (1 - q), by positivity⟩ := by
    apply NNReal.hasSum_coe.mp
    exact (hasSum_geometric_of_lt_one hp.le hq).mul_left B
  have he (n : ℕ) : ENNReal.ofReal (B * Real.exp (-b * n)) = (a n : ℝ≥0∞) := by
    rw [mul_comm (-b), Real.exp_natCast_mul]
    change ENNReal.ofReal ((a n : ℝ≥0) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  let l : ℝ≥0 := ⟨B / (1 - q), by positivity⟩
  have he' : ENNReal.ofReal (B / (1 - Real.exp (-b))) = (l : ℝ≥0∞) := by
    change ENNReal.ofReal (l : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [he']
  simp only [he, ENNReal.tsum_coe_eq ha]
  exact le_rfl

theorem crude_exists_threshold {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧ ∀ E : ℕ → Set Ω,
      (∀ n, MeasurableSet (E n)) →
      (∀ n, P (E n) ≤ ENNReal.ofReal (B * Real.exp (-a * n))) →
      ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
        (∀ u : ℝ, 1 ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (D * Real.exp (-b * u))) ∧
        (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) ≤ ENNReal.ofReal D ∧
        ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ E n → (n : ℝ) + 1 ≤ Y ω := by
  classical
  let b := a / 2
  have hb : 0 < b := by positivity
  let L := B * Real.exp b / (1 - Real.exp (-b))
  have hL : 0 < L := div_pos (by positivity)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)))
  let A := (2 / b) ^ 2
  let D := L + (1 + A * L)
  have hDL : L ≤ D := by dsimp [D]; linarith [show 0 ≤ A * L by positivity]
  refine ⟨D, b, hL.trans_le hDL, hb, ?_⟩
  intro E hm hE
  let w (n : ℕ) := ENNReal.ofReal (Real.exp (b * ((n : ℝ) + 1)))
  let S (ω : Ω) := ∑' n, (E n).indicator (fun _ => w n) ω
  have hSm : Measurable S := Measurable.tsum fun n => measurable_const.indicator (hm n)
  have hS : (∫⁻ ω, S ω ∂P) ≤ ENNReal.ofReal L := by
    rw [show (fun ω => S ω) = (fun ω => ∑' n, (E n).indicator (fun _ => w n) ω) from rfl,
      lintegral_tsum (fun n => (measurable_const.indicator (hm n)).aemeasurable)]
    refine (tsum_le_tsum fun n => ?_).trans (crude_exp_series _ _ (by positivity) hb)
    rw [lintegral_indicator_const (hm n)]
    refine (mul_le_mul_right (hE n) _).trans_eq ?_
    dsimp [w]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_left_comm, ← Real.exp_add, mul_assoc B, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  let Y (ω : Ω) := max 1 (Real.log (S ω).toReal / b)
  have hYm : Measurable Y := measurable_const.max ((hSm.ennreal_toReal.log).div_const b)
  have hfin := ae_lt_top hSm (hS.trans_lt ENNReal.ofReal_lt_top).ne
  have hweight (ω : Ω) {z : ℝ} (hz : z ≤ Real.log (S ω).toReal / b)
      (hs : 0 < (S ω).toReal) : ENNReal.ofReal (Real.exp (b * z)) ≤ S ω := by
    have hz' := (le_div_iff₀ hb).mp hz
    rw [mul_comm] at hz'
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hz')).trans
      (by rw [Real.exp_log hs]; exact ENNReal.ofReal_toReal_le)
  refine ⟨Y, hYm, fun _ => le_max_left _ _, ?_, ?_, ?_⟩
  · intro u hu
    have hsub : {ω | u < Y ω} ⊆ {ω | ENNReal.ofReal (Real.exp (b * u)) ≤ S ω} := by
      intro ω hω
      have hh := (lt_max_iff.mp hω).resolve_left (not_lt_of_ge hu)
      have hs : 0 < (S ω).toReal := by
        by_contra! h
        have hzero := le_antisymm h ENNReal.toReal_nonneg
        rw [hzero, Real.log_zero, zero_div] at hh
        linarith
      exact hweight ω hh.le hs
    refine ((measure_mono hsub).trans (meas_ge_le_lintegral_div hSm.aemeasurable
      (by positivity) ENNReal.ofReal_ne_top)).trans ?_
    refine (ENNReal.div_le_div_right hS _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right hDL (Real.exp_pos _).le
  · have hpoint (ω : Ω) : ENNReal.ofReal (Y ω ^ 2) ≤ 1 + ENNReal.ofReal A * S ω := by
      by_cases hy : Y ω ≤ 1
      · rw [le_antisymm hy (le_max_left _ _)]
        norm_num
      · have hh := (lt_max_iff.mp (lt_of_not_ge hy)).resolve_left (lt_irrefl _)
        have heq : Y ω = Real.log (S ω).toReal / b := max_eq_right hh.le
        have hs : 0 < (S ω).toReal := by
          by_contra! h
          rw [le_antisymm h ENNReal.toReal_nonneg, Real.log_zero, zero_div] at hh
          norm_num at hh
        have hep : Y ω ≤ (2 / b) * Real.exp (b * Y ω / 2) := by
          have he := Real.add_one_le_exp (b * Y ω / 2)
          rw [div_mul_eq_mul_div, le_div_iff₀ hb]
          linarith
        have hsq : Y ω ^ 2 ≤ A * Real.exp (b * Y ω) := by
          calc
            _ ≤ ((2 / b) * Real.exp (b * Y ω / 2)) ^ 2 := by
              gcongr
            _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; congr 2; ring
        apply le_trans (ENNReal.ofReal_le_ofReal hsq)
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A)]
        exact le_add_of_nonneg_of_le zero_le (mul_le_mul_right (hweight ω heq.le hs) _)
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hSm]
    refine (add_le_add_right (mul_le_mul_right hS _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [D]
    linarith
  · filter_upwards [hfin] with ω hω n hn
    have hw : w n ≤ S ω := by
      simpa only [indicator_of_mem hn] using
        (le_tsum n (f := fun k => (E k).indicator (fun _ => w k) ω))
    have hr := ENNReal.toReal_mono hω.ne hw
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
    have hs := (Real.exp_pos _).trans_le hr
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm, ← Real.log_exp (b * ((n : ℝ) + 1))]
    exact Real.log_le_log (Real.exp_pos _) hr

end FPPLattice
