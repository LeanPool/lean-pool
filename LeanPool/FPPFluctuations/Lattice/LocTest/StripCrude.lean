/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes

/-! Prescribed strip paths give finite square-and-strip times and the crude upper test. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem locTest_exists_stripPath {Cs R : ℝ} {N : ℤ} {p x y : Vertex 1}
    (hCs : 12 ≤ Cs) (hR : 1 ≤ R) (hN : 2 ≤ N)
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) :
    ∃ γ : (latticeGraph 1).Walk x y, IsStripWalk 0 N γ ∧ γ.IsPath ∧
      (∀ z ∈ γ.support, InTestSquare Cs p R z) ∧ (γ.length : ℝ) ≤ 2 * ‖point y - point x‖ + 2 := by
  obtain ⟨γ, hs, hp, hl⟩ := exists_isStripWalk_isPath_length_le
    (by simpa only [zero_add] using hN) hxs hys
  have hc : (γ.length : ℝ) ≤ (l1Norm (y - x) : ℝ) + 2 := by exact_mod_cast hl
  have hlen : (γ.length : ℝ) ≤ 2 * ‖point y - point x‖ + 2 :=
    hc.trans (add_le_add (stripCompare_l1Norm_le x y) (le_refl _))
  have hsquare : (γ.length : ℝ) + 2 * R ≤ Cs * R := by
    linarith only [hlen, hR, locTest_norm_displacement_le hx hy,
      mul_le_mul_of_nonneg_right hCs (by linarith : 0 ≤ R)]
  exact ⟨γ, hs, hp, locTest_support_in_square hx γ hsquare, hlen⟩

theorem locTest_squareTime_strip_finite {Cs R : ℝ} {N : ℤ} {p x y : Vertex 1}
    {ω : Config 1} (hCs : 12 ≤ Cs) (hR : 1 ≤ R) (hN : 2 ≤ N)
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) :
    squareTime Cs p R N true ω x y < ⊤ := by
  obtain ⟨γ, hs, _, hsq, _⟩ := locTest_exists_stripPath hCs hR hN hx hy hxs hys
  exact (squareTime_le_walkCost ω γ hsq (fun _ => hs)).trans_lt ENNReal.coe_lt_top

theorem locTest_measure_strip_crude_pair_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) :
    ∃ A B c : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ {Cs R s : ℝ} {N : ℤ} {p x y : Vertex 1}, 12 ≤ Cs → 1 ≤ R → 1 ≤ s → 2 ≤ N →
          ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
          InStrip 0 N x → InStrip 0 N y →
          P {ω | A * (‖point y - point x‖ + s) < (squareTime Cs p R N true ω x y).toReal} ≤
            ENNReal.ofReal (B * Real.exp (-(c * s))) := by
  obtain ⟨B, c, hB, hc, hbound⟩ := measure_walkCost_gt_le F hexp
  refine ⟨2 * B + 1, B, c, by linarith, hB, hc, ?_⟩
  intro P _ hP Cs R s N p x y hCs hR hs hN hx hy hxs hys
  obtain ⟨γ, hg, hp, hsq, hlen⟩ := locTest_exists_stripPath hCs hR hN hx hy hxs hys
  refine (measure_mono ?_).trans ((hbound P hP γ hp.isTrail s (by linarith)).trans ?_)
  · intro ω hω
    have hu := ENNReal.toReal_mono ENNReal.coe_ne_top
      (squareTime_le_walkCost (strip := true) ω γ hsq (fun _ => hg))
    rw [ENNReal.coe_toReal] at hu
    change (2 * B + 1) * (‖point y - point x‖ + s) < _ at hω
    change B * γ.length + s < (walkCost ω γ : ℝ)
    nlinarith only [hω, hu, mul_le_mul_of_nonneg_left hlen hB.le,
      mul_le_mul_of_nonneg_left hs hB.le, norm_nonneg (point y - point x)]
  · apply ENNReal.ofReal_le_ofReal
    gcongr B * Real.exp ?_
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le

end FPPLattice
