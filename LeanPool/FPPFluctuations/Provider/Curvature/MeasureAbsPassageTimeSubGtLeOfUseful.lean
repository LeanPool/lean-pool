/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
import LeanPool.FPPFluctuations.Curvature.Brownian.Third.Scale
import LeanPool.FPPFluctuations.Curvature.Brownian.Third.Chart
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Useful
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Finw12

/-! The passage-time tail centred at the time constant (pl:132–135). -/

public section

namespace FPPCurvature.Provider

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- Assembly for `main:tail`, conditional on the published A-P3 curvature theorem. -/
theorem measure_abs_passageTime_sub_gt_le_of_useful_of_inputs
    (h_contDiff_two_slopeCost_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
      (minWeight F = 0 → F {0} < 1 / 2) →
      (0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb) →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ContDiff ℝ 2 (slopeCost μ) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ) t ≤
          C) ∧
        ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 → ∀ v : ℝ, 1 ≤ v →
      P {ω | C * v ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 3) <
          |(passageTime ω 0 z : ℝ) - μ.val (point z)|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have hU := UsefulLaw.mk' hexp huse₀ huse
  obtain ⟨_, CR, _, hCR, hthird⟩ :=
    scaleR_oneThird_of_useful_of_inputs h_contDiff_two_slopeCost_of_useful F hU P hP μ hμ
  obtain ⟨CB, hCB, henv⟩ := envelopeB_le_mul_scaleR F hU P hP μ hμ 1 le_rfl
  obtain ⟨CT, hCT, htail⟩ :=
    measure_abs_passageTime_sub_gt_le_envelopeB F hU P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
      1
  refine ⟨CT * (CB * CR), mul_pos hCT (mul_pos hCB hCR), fun z hz v hv => ?_⟩
  obtain ⟨n, y, hn, hy, hnorm, _, ht, _, _, hcenter, hlaw⟩ :=
    chart_endpoint_of_ne_zero F P hP μ hμ hz
  let t := (y : ℝ) / n
  let q := ‖point z‖ ^ ((1 : ℝ) / 3)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hy' : |(y : ℝ)| ≤ 1 * n := by rwa [one_mul]
  have hB : envelopeB μ (1 / 10) 1 n t ≤ (CB * CR) * q := by
    have hrq : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ q :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm (by norm_num)
    calc
      _ ≤ CB * scaleR μ n t := henv t ht n hn'
      _ ≤ CB * (CR * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (hthird t ht n hn').2 hCB.le
      _ = (CB * CR) * (n : ℝ) ^ ((1 : ℝ) / 3) := (mul_assoc _ _ _).symm
      _ ≤ (CB * CR) * q := mul_le_mul_of_nonneg_left hrq (mul_nonneg hCB.le hCR.le)
  let cutoff := CT * (CB * CR) * v ^ 2 * q
  have hcut : CT * v ^ 2 * envelopeB μ (1 / 10) 1 n t ≤ cutoff := by
    calc
      _ ≤ CT * v ^ 2 * ((CB * CR) * q) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg hCT.le (sq_nonneg v))
      _ = cutoff := by dsimp [cutoff]; ring
  let A : Set ℝ := {r | cutoff < |r - μ.val (point z)|}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  change P ((fun ω => (passageTime ω 0 z : ℝ)) ⁻¹' A) ≤ _
  rw [hlaw.measure_mem_eq hA]
  refine (measure_mono ?_).trans (htail n hn y hy' v hv)
  intro ω hω
  change cutoff < |(passageTime ω 0 (vtx n y) : ℝ) - μ.val (point z)| at hω
  rw [hcenter] at hω
  exact hcut.trans_lt hω

/-- **A-P2** (`main:tail`). -/
theorem measure_abs_passageTime_sub_gt_le_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 → ∀ v : ℝ, 1 ≤ v →
      P {ω | C * v ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 3) <
          |(passageTime ω 0 z : ℝ) - μ.val (point z)|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  refine measure_abs_passageTime_sub_gt_le_of_useful_of_inputs ?_ F hexp huse₀ huse P hP μ hμ
  intro F _ hexp huse₀ huse P _ hP μ hμ
  obtain ⟨hg, _, hbounds⟩ :=
    slopeCost_contDiff_two_of_useful F ⟨hexp, huse₀, huse⟩ P hP μ hμ
  exact ⟨hg, hbounds⟩

end FPPCurvature.Provider
