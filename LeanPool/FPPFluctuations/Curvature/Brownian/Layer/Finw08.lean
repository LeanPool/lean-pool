/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Profile
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08

/-! Unconditional exports for CJ-LAYER. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- h:layer (pl:3006–3013): attainment, finiteness, moments and stationarity of the layered
profile, for tilts of the window. -/
theorem layeredProfile_attain_moments_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r := by
  exact @layeredProfile_attain_moments_of_useful_of_inputs
    @resp_units_of_useful
    F _ hU P _ hP μ hμ

/-- Lower tail of the layered profile (remote exits, pl:3010–3013), uniform in the start. -/
theorem layeredProfile_lower_tail_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∀ y : ℤ, ∀ v : ℝ, 0 ≤ v →
        P {ω | (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal <
            -(C * ((m : ℝ) * (k : ℝ) ^ 19) + v)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((m : ℝ) * (k : ℝ) ^ 19 + v)))) := by
  exact @layeredProfile_lower_tail_of_useful_of_inputs
    @resp_units_of_useful
    F _ hU P _ hP μ hμ

/-- The real response objects are the source's (h:layer pl:3010–3013, h:U): almost surely every
value of the layered profile is finite, and for every nonempty group the real group value is the
extended group minimum of the source. -/
theorem layeredProfile_finite_groupValue_eq_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      ∀ᵐ ω ∂P,
        (∀ y : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊥ ∧
          layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊤) ∧
        ∀ I : Finset ℤ, I.Nonempty → ∀ (f : ℤ → ℝ) (s : ℤ),
          ((groupValue (k ^ 19) m (respTilt μ k t x) I f s ω : ℝ) : EReal) =
            ⨅ y ∈ I, (((f y : ℝ) : EReal) +
              layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y - s)) := by
  exact @layeredProfile_finite_groupValue_eq_of_useful_of_inputs
    @resp_units_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
