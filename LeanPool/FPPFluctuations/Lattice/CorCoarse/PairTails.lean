/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Data.EReal.Basic

/-! Exponential tails for the two inner-pair tests in the coarse corridor certificate. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corCoarse_measure_lower_pair_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (ε : ℝ) (hε : 0 < ε) :
    ∃ d R : ℝ, 0 < d ∧ 1 ≤ R ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (r : ℝ), R ≤ r →
      ∀ (x y : Vertex 1), ‖point y - point x‖ ≤ 6 * r → ∀ A : Set (Edge 1),
        P {ω | (corTimeIn A ω x y : EReal) < ((μ.val (point (y - x)) - ε * r : ℝ) : EReal)} ≤
          ENNReal.ofReal (Real.exp (-(d * r))) := by
  obtain ⟨D, hD, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let t := ε / (2 * D)
  have ht : 0 < t := by dsimp [t]; positivity
  have htD : D * (t + t) = ε := by dsimp [t]; field_simp; ring
  let d := min t (t ^ 2 / 6)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdt : d ≤ t := min_le_left _ _
  have hd₆ : 6 * d ≤ t ^ 2 := by
    have hh : d ≤ t ^ 2 / 6 := min_le_right _ _
    linarith only [hh]
  refine ⟨d, max 1 d⁻¹, hd, le_max_left _ _, ?_⟩
  intro P _ hP μ hμ r hr x y hxy A
  have hr₀ : 0 ≤ r := zero_le_one.trans ((le_max_left _ _).trans hr)
  have hdr : 1 ≤ d * r := by
    rw [← mul_inv_cancel₀ hd.ne']
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hr) hd.le
  have hsub : {ω | (corTimeIn A ω x y : EReal) < ((μ.val (point (y - x)) - ε * r : ℝ) : EReal)}
      ⊆ {ω | (passageTime ω x y : ℝ) < μ.val (point (y - x)) - ε * r} := by
    intro ω hω
    have hle : (passageTime ω x y : ℝ≥0∞) ≤ corTimeIn A ω x y :=
      le_iInf₂ fun γ _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)
    apply EReal.coe_lt_coe_iff.mp
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans_lt hω
  refine (measure_mono (μ := P) hsub).trans ?_
  by_cases heq : x = y
  · subst y
    have hbad : {ω : Config 1 | (passageTime ω x x : ℝ) < μ.val (point (x - x)) - ε * r} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, passageTime_self, NNReal.coe_zero, sub_self, point_zero, map_zero,
        zero_sub,
        mem_empty_iff_false, iff_false, not_lt, neg_nonpos]
      exact mul_nonneg hε.le hr₀
    rw [hbad, measure_empty]
    exact bot_le
  have hroot : Real.sqrt (‖point y - point x‖ * (d * r)) ≤ t * r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg ht.le hr₀, ?_⟩
    calc
      _ ≤ (6 * r) * (d * r) := mul_le_mul_of_nonneg_right hxy (mul_nonneg hd.le hr₀)
      _ = (6 * d) * r ^ 2 := by ring
      _ ≤ t ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hd₆ (sq_nonneg _)
      _ = _ := by ring
  have hthreshold : D * (Real.sqrt (‖point y - point x‖ * (d * r)) + d * r) ≤ ε * r := by
    calc
      _ ≤ D * (t * r + t * r) := mul_le_mul_of_nonneg_left
        (add_le_add hroot (mul_le_mul_of_nonneg_right hdt hr₀)) hD.le
      _ = ε * r := by rw [← add_mul, ← mul_assoc, htD]
  have hlo := (hmean P hP μ hμ x y heq).1
  refine (measure_mono ?_).trans (htail P hP x y heq (d * r) hdr)
  intro ω hω
  change (passageTime ω x y : ℝ) < μ.val (point (y - x)) - ε * r at hω
  rw [point_sub] at hω
  change _ < |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|
  have hneg := neg_le_abs ((passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P)
  linarith only [hthreshold, hlo, hω, hneg]

theorem corCoarse_measure_upper_pair_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) :
    ∃ A D d : ℝ, 0 < A ∧ 0 < D ∧ 0 < d ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ {k N : ℤ}, |k| ≤ 1 → 2 ≤ N → ∀ {p : Vertex 1}, corInStrip k 0 N p →
      ∀ {r s : ℕ}, 1 ≤ r → r ≤ s → ∀ x ∈ corBox k p r, ∀ y ∈ corBox k p r,
        P {ω | corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
          ENNReal.ofReal (A * r) <
            corTimeIn (corStripEdges k 0 N ∩ corInternalEdges (corBox k p s)) ω x y} ≤
          ENNReal.ofReal (D * Real.exp (-(d * r))) := by
  obtain ⟨D, d, hD, hd, hcost⟩ := measure_walkCost_gt_le F hexp
  refine ⟨8 * D + 1, D, d, by positivity, hD, hd, ?_⟩
  intro P _ hP k N hk hN p hp r s hr hrs x hx y hy
  let B := corStripEdges k 0 N ∩ corInternalEdges (corBox k p s)
  let E : Set (Config 1) := {ω | corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
    ENNReal.ofReal ((8 * D + 1) * r) < corTimeIn B ω x y}
  change P E ≤ _
  by_cases hs : corInStrip k 0 N x ∧ corInStrip k 0 N y
  · obtain ⟨γ, hγpath, hγbox, hγlen⟩ :=
      exists_corWalkIn_box_isPath hk (show 0 + 2 ≤ N by omega) hr hp hx hy hs.1 hs.2
    have hγ : corWalkIn B γ :=
      hγbox.mono (fun _ he => ⟨he.1, fun v hv => corCoarse_box_mono hrs (he.2 v hv)⟩)
    have hlen : (γ.length : ℝ) ≤ 8 * r := by
      obtain ⟨hl, hu, hj, hj'⟩ := (mem_corBox_iff k p x r).mp hx
      obtain ⟨hl', hu', hi, hi'⟩ := (mem_corBox_iff k p y r).mp hy
      have hcol : |corColumn k x - corColumn k y| ≤ 2 * (r : ℤ) :=
        abs_le.mpr ⟨by omega, by omega⟩
      have hrow : |x.2 0 - y.2 0| ≤ 2 * (r : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast (show (γ.length : ℤ) ≤ 8 * (r : ℤ) by omega)
    have hsub : E ⊆ {ω | D * γ.length + r < (walkCost ω γ : ℝ)} := by
      intro ω hω
      change D * γ.length + r < (walkCost ω γ : ℝ)
      apply lt_of_not_ge
      intro hle
      apply (hω.2.2.trans_le (corTimeIn_le_walkCost ω hγ)).not_ge
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hle, mul_le_mul_of_nonneg_left hlen hD.le]
    refine (measure_mono hsub).trans ((hcost P hP γ hγpath.isTrail r (Nat.cast_nonneg _)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD.le)))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hd.le)
  · have hE : E = ∅ := by
      ext ω
      exact ⟨fun h => (hs ⟨h.1, h.2.1⟩).elim, False.elim⟩
    rw [hE, measure_empty]
    exact bot_le

end FPPLattice
