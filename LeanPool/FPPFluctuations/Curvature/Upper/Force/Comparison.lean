/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.BumpPassage
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Simultaneous comparison of ordinary and raised passage times in a finite tube (pl:1241–1243). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem force_eventually_card_tail (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, (D * (n : ℝ) ^ 2) ^ 2 * Real.exp (-Real.sqrt n) < 1 / 8 := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp hs).const_mul (D ^ 2)
  have he : Tendsto (fun n : ℕ => (D * (n : ℝ) ^ 2) ^ 2 * Real.exp (-Real.sqrt n))
      atTop (𝓝 0) := by
    convert h using 1
    · ext n
      simp only [Function.comp_apply]
      rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    · rw [mul_zero]
  exact he.eventually (gt_mem_nhds (by norm_num))

private theorem force_eventually_error_le (A b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ (3 / 4 : ℝ) ≤ b * n := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hb), eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_le_iff₀ hn₀).mp
  rw [mul_div_assoc, ← Real.rpow_sub_one hn₀.ne']
  have he : (3 / 4 : ℝ) - 1 = -(1 / 4) := by norm_num
  rw [he]
  exact (show A * (n : ℝ) ^ (-(1 / 4) : ℝ) < b from hn).le

/-- Two ordinary shape estimates imply a linear gap for every sufficiently separated pair
in a tube having polynomially many vertices and diameter of order `n`. -/
theorem force_measure_small_bump_gap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (v : ℝ≥0) (μ μp : PtNorm 1)
    (hμ : IsTimeConstant P μ) (hμp : IsTimeConstant (P.map (bumpConfig v)) μp)
    (c : ℝ) (hc : 0 < c)
    (hgap : ∀ x y : Vertex 1,
      μ.val (point y - point x) + c * ‖point y - point x‖ ≤ μp.val (point y - point x))
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n → N ≤ n → ∀ V : Finset (Vertex 1),
      (V.card : ℝ) ≤ D * (n : ℝ) ^ 2 →
      (∀ x ∈ V, ∀ y ∈ V, ‖point y - point x‖ ≤ D * n) →
      P {ω | ∃ x ∈ V, ∃ y ∈ V, (n : ℝ) / 2 ≤ ‖point y - point x‖ ∧
        (passageTime (bumpConfig v ω) x y : ℝ) - passageTime ω x y < c / 4 * n} ≤
          ENNReal.ofReal (1 / 4) := by
  obtain ⟨K, hK, hbase⟩ :=
    measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hF.assumptionW
  obtain ⟨Kp, hKp, hbump⟩ :=
    measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le
      (F.map (bumpWeight v)) (assumptionW_map_bumpWeight hF.assumptionW v)
  have hex := (force_eventually_card_tail D).and
    (force_eventually_error_le ((K + Kp) * D ^ (3 / 4 : ℝ)) (c / 4) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hex
  refine ⟨N, fun n hn hNn V hcard hdiam => ?_⟩
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let B (L : ℝ) (ν : PtNorm 1) : Set (Config 1) := {ω |
    ∃ x ∈ V, ∃ y ∈ V, L * (max (n : ℝ) ‖point y - point x‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω x y : ℝ) - ν.val (point y - point x)|}
  have hB (L : ℝ) (ν : PtNorm 1) : MeasurableSet (B L ν) := by
    classical
    have he : B L ν = ⋃ x ∈ V, ⋃ y ∈ V, {ω : Config 1 |
        L * (max (n : ℝ) ‖point y - point x‖) ^ (3 / 4 : ℝ) <
          |(passageTime ω x y : ℝ) - ν.val (point y - point x)|} := by
      ext ω
      simp only [B, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h⟩,
        fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h⟩⟩
    rw [he]
    exact MeasurableSet.biUnion V.countable_toSet fun x _ =>
      MeasurableSet.biUnion V.countable_toSet fun y _ =>
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((measurable_passageTime_real x y).sub_const _))
  have hprob (M : Measure (Config 1)) (A : Set (Config 1))
      (h : M A ≤ ENNReal.ofReal ((V.card : ℝ) ^ 2 * Real.exp (-Real.sqrt n))) :
      M A ≤ ENNReal.ofReal (1 / 8) :=
    h.trans (ENNReal.ofReal_le_ofReal (calc
      _ ≤ (D * (n : ℝ) ^ 2) ^ 2 * Real.exp (-Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
          (Real.exp_pos _).le
      _ ≤ _ := (hN n hNn).1.le))
  have h₁ : P (B K μ) ≤ ENNReal.ofReal (1 / 8) := hprob _ _ (hbase P hP μ hμ n hnR V)
  have h₂ : P ((bumpConfig v) ⁻¹' B Kp μp) ≤ ENNReal.ofReal (1 / 8) := by
    rw [← Measure.map_apply (measurable_bumpConfig v) (hB Kp μp)]
    exact hprob _ _ (hbump _ (isIIDWeights_map_bumpConfig hP v) μp hμp n hnR V)
  have hsub : {ω | ∃ x ∈ V, ∃ y ∈ V, (n : ℝ) / 2 ≤ ‖point y - point x‖ ∧
      (passageTime (bumpConfig v ω) x y : ℝ) - passageTime ω x y < c / 4 * n} ⊆
      B K μ ∪ (bumpConfig v) ⁻¹' B Kp μp := by
    rintro ω ⟨x, hx, y, hy, hdist, hsmall⟩
    by_contra hω
    let r := max (n : ℝ) ‖point y - point x‖
    have hlo := le_max_left (n : ℝ) ‖point y - point x‖
    have hr : r ≤ D * n := max_le
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hD) (hdiam x hx y hy)
    have hpow : r ^ (3 / 4 : ℝ) ≤ D ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by linarith : 0 ≤ D) (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (zero_le_one.trans (hnR.trans hlo)) hr (by norm_num)
    have hsum : (K + Kp) * r ^ (3 / 4 : ℝ) ≤ c / 4 * n := by
      calc
        _ ≤ (K + Kp) * (D ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (add_nonneg hK.le hKp.le)
        _ ≤ _ := by rw [← mul_assoc]; exact (hN n hNn).2
    have hbase' : |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤
        K * r ^ (3 / 4 : ℝ) :=
      le_of_not_gt fun h => hω (Or.inl ⟨x, hx, y, hy, h⟩)
    have hbump' : |(passageTime (bumpConfig v ω) x y : ℝ) - μp.val (point y - point x)| ≤
        Kp * r ^ (3 / 4 : ℝ) :=
      le_of_not_gt fun h => hω (Or.inr ⟨x, hx, y, hy, h⟩)
    have hsep := mul_le_mul_of_nonneg_left hdist hc.le
    linarith only [hgap x y, (abs_le.mp hbase').2, (abs_le.mp hbump').1, hsep, hsum, hsmall]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact add_le_add h₁ h₂

end FPPCurvature
