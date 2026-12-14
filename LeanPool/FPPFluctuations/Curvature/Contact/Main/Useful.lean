/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Main.Main
import LeanPool.FPPFluctuations.Curvature.Contact.Main.Increment
import LeanPool.FPPFluctuations.Curvature.Contact.Init.Flat
import LeanPool.FPPFluctuations.Curvature.Contact.Iter.Imp

/-! Contact bounds, charge integrability, and square increment bounds under the useful-law
assumption.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `c:main` (pl:384–389): `cts_a` holds for some `a > 0`. -/
theorem exists_contactBound_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a : ℝ, 0 < a ∧ ContactBound P μ a :=
  exists_contactBound_of_useful_of_inputs rateFlat_initial_of_useful
    contactBound_of_rateFlat F hU P hP μ hμ

/-- `c:main` in the weak form `J(h) ≤ C_ε e^{εh}`, all charts. -/
theorem corContactMass_le_exp_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * Real.exp (ε * h)) :=
  corContactMass_le_exp_of_useful_of_inputs rateFlat_initial_of_useful
    contactBound_of_rateFlat F hU P hP μ hμ κ ε hκ hε

/-- `c:move`, `c:integrable` (pl:461–466). -/
theorem corShiftCharge_lintegral_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C :=
  corShiftCharge_lintegral_le_of_useful_of_inputs rateFlat_initial_of_useful
    contactBound_of_rateFlat F hU P hP μ hμ κ hκ

/-- `c:stat`, `c:L2` (pl:323–328), exit form. -/
theorem integral_sq_sub_corLinearExit_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| :=
  integral_sq_sub_corLinearExit_le_of_useful_of_inputs rateFlat_initial_of_useful
    contactBound_of_rateFlat F hU P hP μ hμ κ hκ

/-- `c:stat`, entry form. -/
theorem integral_sq_sub_corLinearEntry_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearEntry k N q i ω = (u : EReal) ∧ corLinearEntry k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| :=
  integral_sq_sub_corLinearEntry_le_of_useful_of_inputs rateFlat_initial_of_useful
    contactBound_of_rateFlat F hU P hP μ hμ κ hκ

end FPPCurvature
