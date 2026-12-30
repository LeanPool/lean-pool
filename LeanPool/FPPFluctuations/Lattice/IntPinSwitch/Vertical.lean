/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! A vertical strip chord with large entrance separation has a small lower-tail probability. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

theorem int_pin_vertical_failure_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ), 2 ≤ N → ∀ i : ℤ, D ≤ -(i : ℝ) →
      P {ω | (stripTime 0 N ω (vtx 0 i) (vtx 0 0)).toReal <
        (μ.val (pt2 0 1) - 2 * κ) * -(i : ℝ)} ≤ ENNReal.ofReal ε := by
  obtain ⟨B, K, δ, hB, hK, hδ, ht⟩ :=
    pow_measure_exists_lower_failure F hW P hP μ hμ κ hκ
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hδ).2 tendsto_id)
  obtain ⟨R, hR, hRε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hexp.eventually_lt_const (div_pos hε hK))).exists
  refine ⟨B * (1 + R) / κ, by positivity, fun N hN i hi => ?_⟩
  let d : ℤ := -i
  have hd : 0 ≤ (d : ℝ) := by
    rw [Int.cast_neg]
    exact (by positivity : 0 ≤ B * (1 + R) / κ).trans hi
  have hB' : B * (1 + R) ≤ κ * (d : ℝ) := by
    rw [mul_comm κ, ← div_le_iff₀ hκ, Int.cast_neg]
    exact hi
  refine (measure_mono ?_).trans ((ht i R hR).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    refine ⟨(0, d), ?_⟩
    have hfin : stripTime 0 N ω (vtx 0 i) (vtx 0 0) < ⊤ :=
      stripTime_lt_top (by exact_mod_cast hN) ω
        ⟨le_rfl, Int.natCast_nonneg N⟩ ⟨le_rfl, Int.natCast_nonneg N⟩
    have hfree := ENNReal.toReal_mono hfin.ne
      (passageTime_le_stripTime 0 N ω (vtx 0 i) (vtx 0 0))
    rw [ENNReal.coe_toReal] at hfree
    change (passageTime ω (vtx 0 i) (vtx 0 (i + d)) : ℝ) < _
    rw [show i + d = 0 by dsimp [d]; omega]
    have hnorm := pow_timeConstant_pt2_lower μ 0 (d : ℝ)
    simp only [Int.cast_zero, abs_zero, zero_add, abs_of_nonneg hd]
    rw [abs_of_nonneg hd, abs_zero, mul_zero, sub_zero] at hnorm
    change (stripTime 0 N ω (vtx 0 i) (vtx 0 0)).toReal <
      (μ.val (pt2 0 1) - 2 * κ) * -(i : ℝ) at hω
    rw [← Int.cast_neg] at hω
    nlinarith only [hfree, hω, hnorm, hB']
  · exact (mul_comm K _).le.trans ((lt_div_iff₀ hK).mp hRε).le

end FPPLattice
