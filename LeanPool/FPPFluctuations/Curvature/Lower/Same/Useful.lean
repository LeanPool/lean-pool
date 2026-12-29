/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Mean
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Endpoint
import LeanPool.FPPFluctuations.Curvature.Lower.Strip.Useful
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful
import LeanPool.FPPFluctuations.Curvature.Contact.Main.Useful

/-! # Strip means and common endpoints under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- `p:mean` (pl:1589–1595) in the form used: mean strip cost within `C n^{2/3}` of `n g(y/n)`
(weaker than the source's `C √n log(2+n)`, sufficient for its only use), and adjacent mean
differences within `C n^{-1/16}` of `g'(y/n)`. -/
theorem stripMean_bounds_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ y : ℤ,
      (|deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - κ →
        Integrable (fun ω => (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal) P ∧
        |(∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P) - n * slopeCost μ ((y : ℝ) / n)|
          ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (|deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - 3 * κ / 2 →
        |(∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n (y + 1))).toReal ∂P) -
            (∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P) -
            deriv (slopeCost μ) ((y : ℝ) / n)| ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 16)) := by
  exact stripMean_bounds_of_useful_of_inputs measure_stripTime_gt_passageTime_add_le_of_useful
    secondDiff_le_rpow_and_isC1HolderOnCircle
    F hU P hP μ hμ κ hκ

/-- `p:same` (pl:1562–1595) and the confinement of its proof (pl:1581–1583, used at pl:1676):
uniformly in the regime `p:regime`, with probability tending to one an optimal terminal vertex
of `F_i(a)` is usable for `F_j(a)` at extra cost one, and every optimal terminal vertex of `F_i(a)`
lies within `L = ⌈(log n)^16⌉` of `a`. -/
theorem common_endpoint_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        ∀ i j a : ℤ, -l ≤ i → i < j → j ≤ l → |(a : ℝ) - a₀| ≤ l →
          let price : ℤ → ℤ → ℝ := fun k y =>
            -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
          P {ω | ¬ ∃ y : ℤ,
              (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                pinCost n p b₀ i a ω ∧
              (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤
                pinCost n p b₀ j a ω + 1} ≤ ENNReal.ofReal θ ∧
          P {ω | ∃ y : ℤ, (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a| ∧
              (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                pinCost n p b₀ i a ω} ≤ ENNReal.ofReal θ := by
  exact common_endpoint_of_useful_of_inputs measure_stripTime_gt_passageTime_add_le_of_useful
    secondDiff_le_rpow_and_isC1HolderOnCircle integral_sq_sub_corLinearExit_le_of_useful
    F hU P hP μ hμ c₀ C₀ κ hc₀ hC₀ hκ

/-- `p:same` in the landed shape of `FPPLattice.pow_common_endpoint_of_atom_lt_half` (requested by
block D): `hexp, hatom` replaced by `hU`, `|t n| ≤ 3/2` by `|t n| ≤ T`. -/
theorem pow_common_endpoint_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
      ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ T ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
        (∀ u : ℝ, |u| ≤ w n / (2 * n) →
          |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
      Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
        let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
          lam n * |(y : ℝ) - a n|
        ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
          powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
        ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
          powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0) := by
  exact pow_common_endpoint_of_useful_of_inputs measure_stripTime_gt_passageTime_add_le_of_useful
    secondDiff_le_rpow_and_isC1HolderOnCircle integral_sq_sub_corLinearExit_le_of_useful
    F hU P hP μ hμ T κ hκ

end FPPCurvature
