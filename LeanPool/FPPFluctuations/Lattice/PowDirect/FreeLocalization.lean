/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform length control for all minimizing paths to a prescribed endpoint. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem pow_direct_measure_long_geodesic_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ M D c : ℝ, 1 ≤ M ∧ 0 < D ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ z : Vertex 1,
        P {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧
          walkCost ω γ = passageTime ω 0 z ∧ ⌈M * ‖point z‖⌉₊ ≤ γ.length} ≤
          ENNReal.ofReal (D * Real.exp (-(c * ‖point z‖))) := by
  obtain ⟨a, b, B, ha, hb, hB, hlong⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨A, d, hA, hd, hcost⟩ := measure_walkCost_gt_le F hW.1
  let M := 1 + (2 * A + 1) / a
  let c := min b d
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hc : 0 < c := lt_min hb hd
  refine ⟨M, A + B, c, hM, add_pos hA hB, hc, fun P _ hP z => ?_⟩
  let l := ‖point z‖
  let N := ⌈M * l⌉₊
  obtain ⟨p, hp, hlen⟩ := exists_isPath_length_eq_l1Dist (0 : Vertex 1) z
  let E : Set (Config 1) := {ω | A * p.length + l < (walkCost ω p : ℝ)}
  let H : Set (Config 1) := {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk 0 y),
    γ.IsPath ∧ N ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hl : 0 ≤ l := norm_nonneg _
  have hN : M * l ≤ (N : ℝ) := Nat.le_ceil _
  have hEl := hcost P hP p hp.isTrail l hl
  have hE : P E ≤ ENNReal.ofReal (A * Real.exp (-(c * l))) := by
    refine hEl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      hA.le))
    apply neg_le_neg
    exact (mul_le_mul_of_nonneg_right (min_le_right b d) hl).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hd.le)
  have hH : P H ≤ ENNReal.ofReal (B * Real.exp (-(c * l))) := by
    refine (hlong P hP 0 N).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le))
    apply neg_le_neg
    exact (mul_le_mul_of_nonneg_right (min_le_left b d) hl).trans
      (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hl hM).trans hN) hb.le)
  refine (measure_mono (t := E ∪ H) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hE hH).trans_eq ?_))
  · rintro ω ⟨γ, hγ, hcostγ, hlenγ⟩
    by_cases h : ω ∈ E
    · exact Or.inl h
    right
    refine ⟨z, γ, hγ, hlenγ, ?_⟩
    have hcmp : (walkCost ω γ : ℝ) ≤ walkCost ω p := by
      exact_mod_cast hcostγ ▸ CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω p
    have hup : (walkCost ω p : ℝ) ≤ A * p.length + l := le_of_not_gt h
    have hpL : (p.length : ℝ) ≤ 2 * l := by
      rw [hlen]
      simpa only [Nat.cast_one, one_add_one_eq_two] using l1Dist_zero_le_norm_point z
    have hMa : 2 * A + 1 ≤ a * M := by
      have hh : a * M = a + (2 * A + 1) := by dsimp [M]; field_simp
      linarith only [hh, ha]
    calc
      _ ≤ A * p.length + l := hcmp.trans hup
      _ ≤ (2 * A + 1) * l := by linarith only [mul_le_mul_of_nonneg_left hpL hA.le]
      _ ≤ (a * M) * l := mul_le_mul_of_nonneg_right hMa hl
      _ ≤ a * γ.length := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hN.trans (by exact_mod_cast hlenγ)) ha.le
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

theorem pow_direct_eventually_exp_le_rpow {c : ℝ} (hc : 0 < c) (q : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(c * x)) ≤ x ^ (-q) := by
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q c hc).eventually
    (eventually_lt_nhds zero_lt_one), eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  rw [Real.rpow_neg hx₀.le, ← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hx₀ q)).mpr (by simpa only [mul_comm, mul_neg] using
    hx.le)

end FPPLattice
