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
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Main.Main
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.CorCharge
import LeanPool.FPPFluctuations.Lattice.CorErase
import LeanPool.FPPFluctuations.Lattice.CorIncrement
import LeanPool.FPPFluctuations.Lattice.Exploration.ChartCoupling

/-! Charge integrability and the flat-cost square increment bounds from the contact estimate. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `c:move`, `c:integrable` (pl:461–466).

Conditional on rate flatness at exponent `1 / 20` and the contact iteration theorem. -/
theorem corShiftCharge_lintegral_le_of_useful_of_inputs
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
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C := by
  exact FPPLattice.corShiftCharge_lintegral_le_of_inputs
    (fun F _ hexp hzero P _ hP μ hμ κ hκ => cor_lintegral_erase_le F hexp hzero P hP μ hμ κ hκ)
    F hU.exp_moment hU.assumptionW.2 P hP μ hμ
    (corContactMass_le_exp_of_useful_of_inputs
      h_rateFlat_initial_of_useful h_contactBound_of_rateFlat F hU P hP μ hμ)
    κ hκ

/-- `c:stat`, `c:L2` (pl:323–328), exit form.

Conditional on rate flatness at exponent `1 / 20` and the contact iteration theorem. -/
theorem integral_sq_sub_corLinearExit_le_of_useful_of_inputs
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
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| := by
  exact FPPLattice.integral_sq_sub_corLinearExit_le_of_inputs
    (h_exists_cor_shift_donor_coupling := exists_cor_shift_donor_coupling)
    F hU.exp_moment hU.assumptionW.2 P hP μ hμ
    (corShiftCharge_lintegral_le_of_useful_of_inputs
      h_rateFlat_initial_of_useful h_contactBound_of_rateFlat F hU P hP μ hμ)
    κ hκ

/-- `c:stat`, entry form.

Conditional on rate flatness at exponent `1 / 20` and the contact iteration theorem. -/
theorem integral_sq_sub_corLinearEntry_le_of_useful_of_inputs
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
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearEntry k N q i ω = (u : EReal) ∧ corLinearEntry k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| := by
  exact FPPLattice.integral_sq_sub_corLinearEntry_le_of_inputs
    (h_exists_cor_shift_donor_coupling := exists_cor_shift_donor_coupling)
    F hU.exp_moment hU.assumptionW.2 P hP μ hμ
    (corShiftCharge_lintegral_le_of_useful_of_inputs
      h_rateFlat_initial_of_useful h_contactBound_of_rateFlat F hU P hP μ hμ)
    κ hκ

end FPPCurvature
