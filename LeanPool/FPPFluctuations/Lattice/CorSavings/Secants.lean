/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate
import LeanPool.FPPFluctuations.Lattice.CorRate.Limit
import Mathlib.Analysis.Convex.Slope

/-! Convexity turns a bound at a positive saving into bounds on nearby rate secants. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corSavings_secants_of_endpoint
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) {aMax a d s t : ℝ}
    (hfin : ∀ b < aMax, corRate P μ k z b < ⊤)
    (hcv : ConvexOn ℝ (Iio aMax) (fun b => (corRate P μ k z b).toReal))
    (ha : a < aMax) (hd : 0 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ a / 2)
    (hprice : corRate P μ k z a ≤ ((d * (a / 2) : ℝ) : EReal)) :
    let u := corRate P μ k z s
    let v := corRate P μ k z t
    0 ≤ u ∧ u ≤ v ∧ v < ⊤ ∧ v ≤ u + ((d * (t - s) : ℝ) : EReal) := by
  dsimp only
  have ha₀ : 0 ≤ a := by linarith
  have htMax : t < aMax := (ht.trans (by linarith)).trans_lt ha
  have hsMax := hst.trans_lt htMax
  refine ⟨corRate_nonneg P μ k z s, corRate_mono P μ k z hst, hfin t htMax, ?_⟩
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  let f (b : ℝ) := (corRate P μ k z b).toReal
  have hcoe {b : ℝ} (hb : b < aMax) : (f b : EReal) = corRate P μ k z b :=
    EReal.coe_toReal (hfin b hb).ne
      ((EReal.bot_lt_coe 0).trans_le (corRate_nonneg P μ k z b)).ne'
  have hf₀ : 0 ≤ f t := by
    exact EReal.coe_nonneg.mp ((hcoe htMax).symm ▸ corRate_nonneg P μ k z t)
  have hp : f a ≤ d * (a / 2) := EReal.coe_le_coe_iff.mp ((hcoe ha).trans_le hprice)
  have hta : t < a := by linarith
  have hdiv : (f a - f t) / (a - t) ≤ d := by
    apply (div_le_iff₀ (sub_pos.mpr hta)).mpr
    nlinarith only [hp, hf₀, mul_nonneg hd (sub_nonneg.mpr ht)]
  have hslope := (hcv.slope_mono_adjacent hsMax ha hst' hta).trans hdiv
  have he := (div_le_iff₀ (sub_pos.mpr hst')).mp hslope
  rw [← hcoe htMax, ← hcoe hsMax, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (by linarith only [he])

end FPPLattice
