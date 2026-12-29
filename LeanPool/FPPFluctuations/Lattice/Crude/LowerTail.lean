/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Exponential lower tests for ambient passage times and their union over planar annuli. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem crude_measure_free_lower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) {ε : ℝ} (hε : 0 < ε) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ p x : Vertex 1,
        P {ω | (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * ‖point x - point p‖} ≤
          ENNReal.ofReal (B * Real.exp (-a * ‖point x - point p‖)) := by
  obtain ⟨K, hK, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let t := min 1 (ε / (2 * K))
  let a := t ^ 2
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have ha : 0 < a := by dsimp [a]; positivity
  have hta : a ≤ t := by dsimp [a]; nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have he : K * (t + a) ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp
      (min_le_right 1 (ε / (2 * K)))
    nlinarith only [hh, mul_le_mul_of_nonneg_left hta hK.le]
  refine ⟨Real.exp 1, a, Real.exp_pos _, ha, ?_⟩
  intro P _ hP μ hμ p x
  let r := ‖point x - point p‖
  by_cases hv : 1 ≤ a * r
  · have hpx : p ≠ x := by
      rintro rfl
      norm_num [r] at hv
    have hroot : Real.sqrt (r * (a * r)) = t * r := by
      rw [show r * (a * r) = (t * r) ^ 2 by dsimp [a]; ring]
      exact Real.sqrt_sq (mul_nonneg ht.le (norm_nonneg _))
    have hscale : K * (Real.sqrt (r * (a * r)) + a * r) ≤ ε * r := by
      rw [hroot, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    refine ((measure_mono ?_).trans (htail P hP p x hpx (a * r) hv)).trans ?_
    · intro ω hω
      have hlo := (hmean P hP μ hμ p x hpx).1
      change (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * r at hω
      exact hscale.trans_lt ((by linarith only [hlo, hω] :
        ε * r < -((passageTime ω p x : ℝ) - ∫ w, (passageTime w p x : ℝ) ∂P)).trans_le
          (neg_le_abs _))
    · apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by ring_nf; linarith)
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ]
    rw [← ENNReal.ofReal_one, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith only [lt_of_not_ge hv]))

theorem crude_measure_bad_annulus (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) {ε : ℝ} (hε : 0 < ε) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (p : Vertex 1) (n : ℕ),
        P {ω | ∃ x : Vertex 1, (n : ℝ) ≤ ‖point x - point p‖ ∧
          ‖point x - point p‖ ≤ n + 1 ∧
          (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * ‖point x - point p‖} ≤
          ENNReal.ofReal (B * Real.exp (-a * n)) := by
  classical
  obtain ⟨B, a, hB, ha, hp⟩ := crude_measure_free_lower F hW hε
  let s := a / 4
  have hs : 0 < s := by positivity
  refine ⟨(3 * (1 + 1 / s)) ^ 2 * B, a / 2, by positivity, by positivity, ?_⟩
  intro P _ hP μ hμ p n
  let Bad (x : Vertex 1) :=
    {ω | (n : ℝ) ≤ ‖point x - point p‖ ∧
      ‖point x - point p‖ ≤ n + 1 ∧
      (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * ‖point x - point p‖}
  have hbad (x : Vertex 1) : P (Bad x) ≤ ENNReal.ofReal (B * Real.exp (-a * n)) := by
    by_cases hx : (n : ℝ) ≤ ‖point x - point p‖
    · have hsubset : Bad x ⊆
          {ω | (passageTime ω p x : ℝ) < μ.val (point x - point p) - ε * ‖point x - point p‖} :=
        fun _ hw => hw.2.2
      refine ((measure_mono hsubset).trans (hp P hP μ hμ p x)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left hx ha.le])) hB.le
    · simp [Bad, hx]
  let V := stripCompareBox p (n + 1)
  have hsub : {ω | ∃ x : Vertex 1, ω ∈ Bad x} ⊆ ⋃ x ∈ V, Bad x := by
    rintro ω ⟨x, hx⟩
    exact mem_iUnion₂.mpr ⟨x, stripCompare_mem_box (by simpa only [Nat.cast_add, Nat.cast_one]
      using hx.2.1), hx⟩
  have hcard : (V.card : ℝ) ≤ (3 * ((n : ℝ) + 1)) ^ 2 := by
    refine (by exact_mod_cast stripCompare_card_box_le p (n + 1) :
      (V.card : ℝ) ≤ (2 * ((n : ℝ) + 1) + 1) ^ 2).trans ?_
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum (fun x _ => hbad x)))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : (n : ℝ) + 1 ≤ (1 + 1 / s) * Real.exp (s * n) := by
    have h₁ := Real.add_one_le_exp (s * n)
    have h₂ : (n : ℝ) ≤ Real.exp (s * n) / s := by
      apply (le_div_iff₀ hs).mpr
      linarith
    have h₃ : 1 ≤ Real.exp (s * n) := Real.one_le_exp (by positivity)
    rw [add_mul, one_mul, one_div, mul_comm s⁻¹, ← div_eq_mul_inv]
    linarith
  calc
    _ ≤ (3 * ((1 + 1 / s) * Real.exp (s * n))) ^ 2 * (B * Real.exp (-a * n)) := by gcongr
    _ = _ := by
      rw [show 3 * ((1 + 1 / s) * Real.exp (s * n)) =
          (3 * (1 + 1 / s)) * Real.exp (s * n) by ring, mul_pow, ← Real.exp_natCast_mul]
      push_cast
      rw [show (3 * (1 + 1 / s)) ^ 2 * Real.exp (2 * (s * n)) * (B * Real.exp (-a * n)) =
          ((3 * (1 + 1 / s)) ^ 2 * B) * (Real.exp (2 * (s * n)) * Real.exp (-a * n)) by ring,
        ← Real.exp_add]
      congr 2
      dsimp [s]
      ring

end FPPLattice
