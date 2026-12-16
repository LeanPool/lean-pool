/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments

/-! Uniform real moments from exponential bounds at polynomial thresholds. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

theorem regMean_exists_lintegral_pow_le (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ)
    (d k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {X : Ω → ℝ}, Measurable X → (∀ ω, 0 ≤ X ω) →
      ∀ a : ℝ, 0 ≤ a →
      (∀ j : ℕ, P {ω | a * ((j : ℝ) + 1) ^ d < X ω} ≤
        ENNReal.ofReal (A * Real.exp (-δ * j))) →
      (∫⁻ ω, ENNReal.ofReal (X ω ^ k) ∂P) ≤ ENNReal.ofReal (B * a ^ k) := by
  let b (j : ℕ) : ℝ := ((j : ℝ) + 2) ^ (d * k) * (A * Real.exp (-δ * j))
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hs : Summable b := by
    refine (((summable_nat_add_iff 2).2
      (Real.summable_pow_mul_exp_neg_nat_mul (d * k) hδ)).mul_left
      (A * Real.exp (2 * δ))).congr fun j => ?_
    dsimp [b]
    push_cast
    rw [show -δ * (j + 2 : ℝ) = -δ * j - 2 * δ by ring,
      sub_eq_add_neg, Real.exp_add]
    rw [show Real.exp (-(2 * δ)) = (Real.exp (2 * δ))⁻¹ from Real.exp_neg _]
    field_simp [Real.exp_ne_zero]
  let B := 1 + ∑' j, b j
  refine ⟨B, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hb), ?_⟩
  intro Ω _ P _ X hX hn a ha ht
  classical
  let E (j : ℕ) : Set Ω := {ω | a * ((j : ℝ) + 1) ^ d < X ω}
  let f (j : ℕ) : Ω → ℝ≥0∞ :=
    (E j).indicator fun _ => ENNReal.ofReal (a ^ k * ((j : ℝ) + 2) ^ (d * k))
  have hmE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const hX
  have hp : ∀ᵐ ω ∂P,
      ENNReal.ofReal (X ω ^ k) ≤ ENNReal.ofReal (a ^ k) + ∑' j, f j ω := by
    filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA.le hδ ht] with ω he
    let m := Nat.find he
    have hg : ω ∉ E m := Nat.find_spec he
    have hbound : X ω ≤ a * ((m : ℝ) + 1) ^ d := le_of_not_gt hg
    cases hm : m with
    | zero =>
      rw [hm, Nat.cast_zero, zero_add, one_pow, mul_one] at hbound
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hn _) hbound _)).trans le_self_add
    | succ j =>
      have hbad : ω ∈ E j := by
        by_contra hj
        exact Nat.find_min he (show j < m by rw [hm]; exact Nat.lt_succ_self j) hj
      rw [hm, Nat.cast_succ, add_assoc, one_add_one_eq_two] at hbound
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hn _) hbound k)).trans ?_
      rw [mul_pow, ← pow_mul, show ENNReal.ofReal (a ^ k * ((j : ℝ) + 2) ^ (d * k)) = f j ω from
        (indicator_of_mem hbad (fun _ => ENNReal.ofReal (a ^ k * ((j : ℝ) + 2) ^ (d * k)))).symm]
      exact (le_tsum (f := fun i => f i ω) j).trans le_add_self
  have hfint : (∫⁻ ω, ∑' j, f j ω ∂P) ≤ ENNReal.ofReal (a ^ k * ∑' j, b j) := by
    rw [lintegral_tsum (fun j => (measurable_const.indicator (hmE j)).aemeasurable),
      ← hs.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (pow_nonneg ha _) (hb
        j))
        (hs.mul_left _)]
    refine tsum_le_tsum fun j => ?_
    rw [show (∫⁻ ω, f j ω ∂P) = ENNReal.ofReal (a ^ k * ((j : ℝ) + 2) ^ (d * k)) * P (E j)
      from lintegral_indicator_const (hmE j) _]
    refine (mul_le_mul_right (ht j) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine (lintegral_mono_ae hp).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_right hfint _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (pow_nonneg ha _) (tsum_nonneg hb))]
  congr 1
  dsimp [B]
  ring

theorem regMean_integral_pow_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ ω, ENNReal.ofReal (X ω ^ k) ∂P) ≤ ENNReal.ofReal B) :
    Integrable (fun ω => X ω ^ k) P ∧ (∫ ω, X ω ^ k ∂P) ≤ B := by
  have hm := (hX.pow_const k).aestronglyMeasurable (μ := P)
  have hnn := ae_of_all P fun ω => pow_nonneg (hn ω) k
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm hnn).mp hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem regMean_lintegral_pow_four_restrict_le {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {E : Set Ω} (hE : MeasurableSet E) :
    (∫⁻ ω in E, ENNReal.ofReal (X ω ^ 4) ∂P) ≤
      (∫⁻ ω, ENNReal.ofReal (X ω ^ 8) ∂P) ^ (1 / 2 : ℝ) * (P E) ^ (1 / 2 : ℝ) := by
  let U (ω : Ω) := ENNReal.ofReal (X ω ^ 4)
  let V : Ω → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hU : Measurable U := (hX.pow_const 4).ennreal_ofReal
  have hV : Measurable V := measurable_const.indicator hE
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hU.aemeasurable hV.aemeasurable
  have hprod : U * V = E.indicator U := by
    funext ω
    by_cases hw : ω ∈ E <;> simp [V, hw]
  have hV₂ : (fun ω => V ω ^ (2 : ℝ)) = V := by
    funext ω
    by_cases hw : ω ∈ E <;> simp [V, hw]
  have hU₂ : (fun ω => U ω ^ (2 : ℝ)) = (fun ω => ENNReal.ofReal (X ω ^ 8)) := by
    funext ω
    dsimp only [U]
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hX₀ ω) _) (by norm_num), Real.rpow_two,
      ← pow_mul]
  have hVi : (∫⁻ ω, V ω ∂P) = P E := by rw [lintegral_indicator_const hE, one_mul]
  rw [hprod, lintegral_indicator hE, hU₂, hV₂, hVi] at h
  exact h

end FPPLattice
