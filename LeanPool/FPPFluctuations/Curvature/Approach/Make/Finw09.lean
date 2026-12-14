/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Make.Main
import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Finw09

/-! Unconditional exports for CK-MAKE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Lemma e:make (pl:3856–3862): the change lowers only the weights of `P₀`, reads only `P₀` and
fresh randomness, has output density at most `C_F` given the outside of `P₀`; the test `G_z^*`
reads only `P₁`, has probability at least `1 − ξ`, and on it the changed field satisfies the three
conclusions with probability at least `1/2` over the fresh randomness. -/
theorem approach_make_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
    ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ) (Gstar : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
      (T : ∀ (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ), LocalChange (fun _ : Edge 1 => F)
        (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1) (ENNReal.ofReal CF)),
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
      2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
      hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
      ∀ κ y : ℤ,
        MeasurableSet (Gstar k t ρ κ y) ∧
        IsDeterminedOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 3)ᶜ (Gstar k t ρ κ y) ∧
        ENNReal.ofReal (1 - ξ) ≤ P (Gstar k t ρ κ y) ∧
        (T k t ρ κ y).IsDecreasing ∧
        (T k t ρ κ y).ReadsOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1)ᶜ ∧
        ∀ ω ∈ Gstar k t ρ κ y, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y
          (hgt k t ρ) Hmax M₀ ((T k t ρ κ y).toFun (ω, u))} := by
  exact @approach_make_of_useful_of_inputs
    @approach_rate_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
