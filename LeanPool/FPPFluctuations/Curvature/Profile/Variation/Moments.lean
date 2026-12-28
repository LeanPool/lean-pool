/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-! Exponential moments from discrete tail bounds and the corresponding Markov estimate. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

theorem variation_lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A c C : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hC : 0 < C) :
    ∃ lam K : ℝ, 0 < lam ∧ 1 ≤ K ∧
      ∀ f : Ω → ℝ≥0∞, Measurable f →
        (∀ n : ℕ, P {ω | ENNReal.ofReal (Real.exp (lam * (A * (n + 4)))) < f ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c * (n + 1))))) →
        (∫⁻ ω, f ω ∂P) ≤ ENNReal.ofReal K := by
  classical
  let lam := c / (2 * A)
  have hlam : 0 < lam := div_pos hc (by positivity)
  have hlamA : lam * A = c / 2 := by dsimp [lam]; field_simp
  let k₀ := Real.exp (lam * (A * 5))
  let r := Real.exp (-(c / 2))
  have hr₀ : 0 < r := Real.exp_pos _
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let k₁ := C * Real.exp (3 * c / 2)
  have hk₁ : 0 ≤ k₁ := mul_nonneg hC.le (Real.exp_pos _).le
  let K := k₀ + k₁ * (1 - r)⁻¹
  have hk₀ : 1 ≤ k₀ := Real.one_le_exp_iff.mpr (by positivity)
  have hK : 1 ≤ K := hk₀.trans (le_add_of_nonneg_right
    (mul_nonneg hk₁ (inv_nonneg.mpr (sub_nonneg.mpr hr.le))))
  refine ⟨lam, K, hlam, hK, ?_⟩
  intro f hf htail
  let T (n : ℕ) := {ω | ENNReal.ofReal (Real.exp (lam * (A * (n + 4)))) < f ω}
  let g (n : ℕ) : Ω → ℝ≥0∞ := (T n).indicator fun _ =>
    ENNReal.ofReal (Real.exp (lam * (A * (n + 5))))
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_lt measurable_const hf
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hT n)
  have hbound (ω : Ω) : f ω ≤ ENNReal.ofReal k₀ + ∑' n, g n ω := by
    by_cases ht : f ω = ∞
    · have hbig (n : ℕ) : ENNReal.ofReal (Real.exp (lam * (A * (n + 5)))) ≤ ∑' n, g n ω := by
        have hn : ω ∈ T n := by simp [T, ht]
        have he : g n ω = _ := Set.indicator_of_mem hn _
        rw [← he]
        exact le_tsum (f := fun i => g i ω) n
      have hinfty : ∑' n, g n ω = ∞ := by
        by_contra ht'
        obtain ⟨n, hn⟩ := exists_nat_gt ((∑' n, g n ω).toReal / (lam * A))
        have hh := (ENNReal.ofReal_le_iff_le_toReal ht').mp (hbig n)
        have hprod := (div_lt_iff₀ (mul_pos hlam hA)).mp hn
        have hexp := Real.add_one_le_exp (lam * (A * (n + 5)))
        nlinarith only [hh, hprod, hexp, mul_pos hlam hA]
      simp [ht, hinfty]
    · have hex : ∃ n : ℕ, f ω ≤ ENNReal.ofReal (Real.exp (lam * (A * (n + 5)))) := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((f ω).toReal / (lam * A))
        refine ⟨n, (ENNReal.le_ofReal_iff_toReal_le ht (Real.exp_pos _).le).mpr ?_⟩
        have hprod := (div_lt_iff₀ (mul_pos hlam hA)).mp hn
        have hexp := Real.add_one_le_exp (lam * (A * (n + 5)))
        nlinarith only [hprod, hexp, mul_pos hlam hA]
      generalize hn : Nat.find hex = n
      have hh := Nat.find_spec hex
      rw [hn] at hh
      cases n with
      | zero => exact (by simpa [k₀] using hh : f ω ≤ ENNReal.ofReal k₀).trans le_self_add
      | succ n =>
        have hl := Nat.find_min hex (show n < Nat.find hex by omega)
        have he : (n : ℝ) + 5 = ((n + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
        have hω : ω ∈ T (n + 1) := by
          change ENNReal.ofReal (Real.exp (lam * (A * (((n + 1 : ℕ) : ℝ) + 4)))) < f ω
          rw [← he]
          exact lt_of_not_ge hl
        apply le_add_of_le_right
        have heq : g (n + 1) ω = _ := Set.indicator_of_mem hω _
        exact (hh.trans heq.ge).trans (le_tsum (f := fun i => g i ω) (n + 1))
  have hint (n : ℕ) : (∫⁻ ω, g n ω ∂P) ≤ ENNReal.ofReal (k₁ * r ^ n) := by
    dsimp only [g]
    rw [lintegral_indicator_const (hT n)]
    refine le_trans (b := ENNReal.ofReal (Real.exp (lam * (A * (n + 5)))) *
      ENNReal.ofReal (C * Real.exp (-(c * (n + 1))))) ?_ ?_
    · gcongr
      exact htail n
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [k₁, r]
    rw [← Real.exp_natCast_mul, mul_left_comm (Real.exp _), ← Real.exp_add, mul_assoc C,
      ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    linarith only [show lam * (A * ((n : ℝ) + 5)) = (c / 2) * (n + 5) by
      rw [← hlamA]; ring]
  calc
    (∫⁻ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal k₀ + ∑' n, g n ω ∂P :=
      lintegral_mono hbound
    _ ≤ ENNReal.ofReal k₀ + ∑' n, ENNReal.ofReal (k₁ * r ^ n) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun n => (hg n).aemeasurable)]
      exact add_le_add_right (tsum_le_tsum hint) _
    _ = ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hk₁ (pow_nonneg hr₀.le n))
        ((summable_geometric_of_lt_one hr₀.le hr).mul_left k₁)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀.le hr, ← ENNReal.ofReal_add
        (Real.exp_pos _).le (mul_nonneg hk₁ (inv_nonneg.mpr (sub_nonneg.mpr hr.le)))]

theorem variation_measure_le_exp_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) {K H : ℝ}
    (hi : (∫⁻ ω, f ω ∂P) ≤ ENNReal.ofReal K)
    {E : Set Ω} (hE : ∀ ω ∈ E, ENNReal.ofReal (Real.exp H) ≤ f ω) :
    P E ≤ ENNReal.ofReal (K * Real.exp (-H)) := by
  have hsubset : E ⊆ {ω | ENNReal.ofReal (Real.exp H) ≤ f ω} := fun ω hω => hE ω hω
  have hm := (measure_mono hsubset).trans
    ((meas_ge_le_lintegral_div hf.aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos H))) ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hi _))
  rwa [← ENNReal.ofReal_div_of_pos (Real.exp_pos H), div_eq_mul_inv, ← Real.exp_neg] at hm

end FPPCurvature
