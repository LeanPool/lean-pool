/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Defs.API
import Mathlib.Tactic.NormNum

/-! The contact bound and its exponential consequence, conditional on the rate inputs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `c:main` (pl:384–389): `cts_a` holds for some `a > 0`.

Conditional on rate flatness at exponent `1 / 20` and the contact iteration theorem. -/
theorem exists_contactBound_of_useful_of_inputs
    (h_rateFlat_initial_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      RateFlat P μ (1 / 20))
    (h_contactBound_of_rateFlat : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K a : ℝ) (_ha : 0 < a) (_haK : a < K) (_hR : RateFlat P μ K),
      ContactBound P μ a)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a : ℝ, 0 < a ∧ ContactBound P μ a := by
  refine ⟨1 / 40, by norm_num, ?_⟩
  exact h_contactBound_of_rateFlat F hU P hP μ hμ (1 / 20) (1 / 40)
    (by norm_num) (by norm_num) (h_rateFlat_initial_of_useful F hU P hP μ hμ)

/-- `c:main` in the weak form `J(h) ≤ C_ε e^{εh}`, all charts.

Conditional on rate flatness at exponent `1 / 20` and the contact iteration theorem. -/
theorem corContactMass_le_exp_of_useful_of_inputs
    (h_rateFlat_initial_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      RateFlat P μ (1 / 20))
    (h_contactBound_of_rateFlat : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K a : ℝ) (_ha : 0 < a) (_haK : a < K) (_hR : RateFlat P μ K),
      ContactBound P μ a)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * Real.exp (ε * h)) := by
  obtain ⟨a, ha, hbound⟩ := exists_contactBound_of_useful_of_inputs
    h_rateFlat_initial_of_useful h_contactBound_of_rateFlat F hU P hP μ hμ
  exact ContactBound.le_exp ha hbound κ ε hκ hε

end FPPCurvature
