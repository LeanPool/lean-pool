/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform exponential estimates from a positive reference mean and a lower-tail envelope. -/

public section

open MeasureTheory Set Filter FPPLattice
open scoped ENNReal

namespace FPPCurvature

/-- An exponential tail at integer thresholds gives a uniform smaller exponential moment. -/
theorem posLem_integral_exp_of_tail {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {V : Ω → ℝ}, Measurable V →
      (∀ j : ℕ, P {ω | (j : ℝ) + 1 < V ω} ≤
        ENNReal.ofReal (A * Real.exp (-(c * j)))) →
      Integrable (fun ω => Real.exp (c / 2 * V ω)) P ∧
        ∫ ω, Real.exp (c / 2 * V ω) ∂P ≤ B := by
  let ρ := c / 2
  let b (j : ℕ) := (A * Real.exp c) * Real.exp (-(ρ * j))
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hs : Summable b := by
    have hnegative : -ρ < 0 := by dsimp [ρ]; linarith
    have hg : Summable (fun j : ℕ => Real.exp (-ρ) ^ j) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 hnegative)
    refine (hg.mul_left (A * Real.exp c)).congr fun j => ?_
    rw [← Real.exp_natCast_mul]
    congr 2
    ring
  let B := Real.exp ρ + ∑' j, b j
  refine ⟨B, add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg hb), ?_⟩
  intro Ω _ P _ V hV ht
  classical
  let E (j : ℕ) := {ω | (j : ℝ) + 1 < V ω}
  let f (j : ℕ) : Ω → ℝ≥0∞ :=
    (E j).indicator fun _ => ENNReal.ofReal (Real.exp (ρ * ((j : ℝ) + 2)))
  have hE j : MeasurableSet (E j) := measurableSet_lt measurable_const hV
  have ht' (j : ℕ) : P (E j) ≤ ENNReal.ofReal (A * Real.exp (-c * j)) := by
    simpa only [neg_mul] using ht j
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (ρ * V ω)) ≤
      ENNReal.ofReal (Real.exp ρ) + ∑' j, f j ω := by
    filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA.le hc ht'] with ω he
    let m := Nat.find he
    have hm : V ω ≤ (m : ℝ) + 1 := le_of_not_gt (Nat.find_spec he)
    have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
    cases hm' : m with
    | zero =>
      rw [hm', Nat.cast_zero, zero_add] at hm
      have h := mul_le_mul_of_nonneg_left hm hρ
      rw [mul_one] at h
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)).trans le_self_add
    | succ j =>
      have hj : ω ∈ E j := by
        by_contra hn
        exact Nat.find_min he (show j < m by rw [hm']; exact Nat.lt_succ_self j) hn
      rw [hm', Nat.cast_succ, add_assoc, one_add_one_eq_two] at hm
      have hh := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hρ))
      have heq : f j ω = ENNReal.ofReal (Real.exp (ρ * ((j : ℝ) + 2))) := indicator_of_mem hj _
      rw [← heq] at hh
      exact hh.trans ((le_tsum (f := fun i => f i ω) j).trans le_add_self)
  have hbound : (∫⁻ ω, ENNReal.ofReal (Real.exp (ρ * V ω)) ∂P) ≤ ENNReal.ofReal B := by
    refine (lintegral_mono_ae hdom).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg hb),
      lintegral_tsum (fun j => (measurable_const.indicator (hE j)).aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg hb hs]
    refine add_le_add_right (tsum_le_tsum fun j => ?_) _
    rw [show (∫⁻ ω, f j ω ∂P) = ENNReal.ofReal (Real.exp (ρ * ((j : ℝ) + 2))) * P (E j)
      from lintegral_indicator_const (hE j) _]
    refine (mul_le_mul_right (ht j) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply congrArg ENNReal.ofReal
    dsimp [b]
    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [ρ]
    ring
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (ρ * V ω)) P :=
    (measurable_const.mul hV).exp.aestronglyMeasurable
  have hn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (ρ * V ω) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hi := (lintegral_ofReal_ne_top_iff_integrable hmeas hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hB₀ : 0 ≤ B := add_nonneg (Real.exp_pos _).le (tsum_nonneg hb)
  exact ⟨hi, by
    rw [integral_eq_lintegral_of_nonneg_ae hn hmeas, ← ENNReal.toReal_ofReal hB₀]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound⟩

private theorem posLem_exp_le (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (max x 0) := by
  by_cases hx : |x| ≤ 1
  · have hb := Real.exp_bound hx (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, sq_abs] at hb
    have hp : 1 ≤ Real.exp (max x 0) := Real.one_le_exp (le_max_right _ _)
    have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg x)
    nlinarith only [le_of_abs_le hb, hh, sq_nonneg x]
  · have hx' : 1 < |x| := lt_of_not_ge hx
    by_cases hn : 0 ≤ x
    · rw [abs_of_nonneg hn] at hx'
      rw [max_eq_left hn]
      have h := le_mul_of_one_le_left (Real.exp_pos x).le
        (show 1 ≤ x ^ 2 by nlinarith only [hx', sq_nonneg (x - 1)])
      linarith only [h, hn]
    · have hnx := le_of_not_ge hn
      rw [abs_of_nonpos hnx] at hx'
      rw [max_eq_right hnx, Real.exp_zero, mul_one]
      have he := Real.exp_le_one_iff.2 hnx
      nlinarith only [he, hx', sq_nonneg (x + 1)]

private theorem posLem_sq_exp_le {ρ lam v : ℝ} (hρ : 0 < ρ) (hlam : lam ≤ ρ / 2) (hv : 0 ≤ v) :
    v ^ 2 * Real.exp (lam * v) ≤ (2 / (ρ / 2) ^ 2) * Real.exp (ρ * v) := by
  have h := Real.pow_div_factorial_le_exp (ρ / 2 * v) (by positivity) 2
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, mul_one, mul_pow] at h
  have hv' : v ^ 2 ≤ (2 / (ρ / 2) ^ 2) * Real.exp (ρ / 2 * v) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < (ρ / 2) ^ 2 by positivity)).2
    have hh := (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp h
    simpa only [mul_comm] using hh
  calc v ^ 2 * Real.exp (lam * v) ≤ ((2 / (ρ / 2) ^ 2) * Real.exp (ρ / 2 * v)) *
      Real.exp (ρ / 2 * v) :=
        mul_le_mul hv' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam hv))
          (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A positive uniform mean and an exponential lower-tail envelope give a uniform Laplace bound. -/
theorem posLem_uniform_exp_of_mean {ρ B K m : ℝ} (hρ : 0 < ρ) (hB : 0 < B) (hK : 0 ≤ K)
    (hm : 0 < m) :
    ∃ lam b : ℝ, 0 < lam ∧ 0 < b ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {Z V : Ω → ℝ},
      Measurable Z → (∀ ω, 0 ≤ V ω) → (∀ ω, -V ω ≤ Z ω ∧ Z ω ≤ K) →
      Integrable (fun ω => Real.exp (ρ * V ω)) P →
      (∫ ω, Real.exp (ρ * V ω) ∂P) ≤ B → m ≤ ∫ ω, Z ω ∂P →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * Z ω))) ∂P) ≤ ENNReal.ofReal (Real.exp (-b)) := by
  let D := 2 / (ρ / 2) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let C := K ^ 2 + D * B
  have hC : 0 < C := by dsimp [C]; positivity
  let lam := min (ρ / 2) (m / (2 * C))
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamρ : lam ≤ ρ / 2 := min_le_left _ _
  have hlamC : lam * C ≤ m / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp
      (show lam ≤ m / (2 * C) from min_le_right _ _)
    linarith only [h]
  refine ⟨lam, lam * m / 2, hlam, by positivity, ?_⟩
  intro Ω _ P _ Z V hZ hV hZV hI hIle hmean
  let U (ω : Ω) := Real.exp (ρ * V ω)
  have hZint : Integrable Z P := by
    refine (integrable_const K |>.add (hI.div_const ρ)).mono' hZ.aestronglyMeasurable ?_
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs]
    have hv : V ω ≤ U ω / ρ := by
      apply (le_div_iff₀ hρ).2
      have h := Real.add_one_le_exp (ρ * V ω)
      dsimp [U]
      linarith only [h]
    change |Z ω| ≤ K + U ω / ρ
    exact abs_le.2 ⟨by linarith only [(hZV ω).1, hv, hK],
      by linarith only [(hZV ω).2, hv, hV ω]⟩
  let R (ω : Ω) := K ^ 2 + D * U ω
  have hRint : Integrable R P := (integrable_const _).add (hI.const_mul D)
  have hRle : ∫ ω, R ω ∂P ≤ C := by
    rw [show (∫ ω, R ω ∂P) = _ from integral_add (integrable_const _) (hI.const_mul D),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hIle hD.le) _
  let Y (ω : Ω) := Real.exp (-(lam * Z ω))
  let J (ω : Ω) := 1 - lam * Z ω + lam ^ 2 * R ω
  have hJ : Integrable J P :=
    ((integrable_const _).sub (hZint.const_mul lam)).add (hRint.const_mul _)
  have hle ω : Y ω ≤ J ω := by
    have hrem : Z ω ^ 2 * Real.exp (max (-(lam * Z ω)) 0) ≤ R ω := by
      by_cases hz : 0 ≤ Z ω
      · rw [max_eq_right (neg_nonpos.mpr (mul_nonneg hlam.le hz)), Real.exp_zero, mul_one]
        exact (pow_le_pow_left₀ hz (hZV ω).2 2).trans
          (le_add_of_nonneg_right (by dsimp [U]; positivity))
      · have hz' : 0 ≤ -Z ω := neg_nonneg.mpr (le_of_not_ge hz)
        have hZv : -Z ω ≤ V ω := by linarith only [(hZV ω).1]
        rw [max_eq_left (by nlinarith only [mul_nonneg hlam.le hz'] : 0 ≤ -(lam * Z ω))]
        have hsq : Z ω ^ 2 ≤ V ω ^ 2 := by
          simpa only [neg_sq] using pow_le_pow_left₀ hz' hZv 2
        have hE : Real.exp (-(lam * Z ω)) ≤ Real.exp (lam * V ω) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hZv hlam.le])
        exact (mul_le_mul hsq hE (Real.exp_pos _).le (sq_nonneg _)).trans
          ((posLem_sq_exp_le hρ hlamρ (hV ω)).trans (le_add_of_nonneg_left (sq_nonneg _)))
    calc
      Y ω ≤ 1 + (-(lam * Z ω)) + (-(lam * Z ω)) ^ 2 * Real.exp (max (-(lam * Z ω)) 0) :=
        posLem_exp_le _
      _ = 1 - lam * Z ω + lam ^ 2 * (Z ω ^ 2 * Real.exp (max (-(lam * Z ω)) 0)) := by ring
      _ ≤ J ω := add_le_add_right (mul_le_mul_of_nonneg_left hrem (sq_nonneg _)) _
  have hYm : Measurable Y := (measurable_const.mul hZ).neg.exp
  have hY : Integrable Y P := hJ.mono' hYm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact hle ω)
  have hJle : ∫ ω, J ω ∂P ≤ 1 - lam * m / 2 := by
    rw [show (∫ ω, J ω ∂P) = _ from integral_add
        ((integrable_const _).sub (hZint.const_mul lam)) (hRint.const_mul _),
      integral_sub (integrable_const _) (hZint.const_mul lam),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hmean hlam.le,
      mul_le_mul_of_nonneg_left hRle (sq_nonneg lam), mul_le_mul_of_nonneg_left hlamC hlam.le]
  have hexp : 1 - lam * m / 2 ≤ Real.exp (-(lam * m / 2)) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(lam * m / 2))
  have hYle := (integral_mono hY hJ hle).trans (hJle.trans hexp)
  rw [← ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hYle

end FPPCurvature
