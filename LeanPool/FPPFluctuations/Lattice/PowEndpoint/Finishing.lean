/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.PowEndpoint
import LeanPool.FPPFluctuations.Lattice.CorIncrement.Bounds
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing

/-! Unconditional exports for POW-ENDPOINT. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem pow_common_endpoint_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
      ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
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
  exact pow_common_endpoint_of_atom_lt_half_of_inputs @integral_sq_sub_corLinearEntry_le
    @isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ

end FPPLattice
