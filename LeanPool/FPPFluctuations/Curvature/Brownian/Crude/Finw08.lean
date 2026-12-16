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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Crude
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Constant

/-! Unconditional exports for CJ-CRUDE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- h:crude (pl:3045–3047) and the truncation of the lag integral (pl:3052–3053), for normalized
prices. -/
theorem groupValue_crude_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ζ a : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) (ha : 0 < a) :
    (∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ I : Finset ℤ, I.Nonempty →
      (∀ y ∈ I, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ f : ℤ → ℝ, (∀ y ∈ I, 0 ≤ f y) → (∃ y ∈ I, f y = 0) → ∀ s : ℤ, s = 0 ∨ s = respShift μ k t →
        Integrable (fun ω => |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r) P ∧
        ∫ ω, |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r ∂P ≤
          (C * ((m : ℝ) * (k : ℝ) ^ 19)) ^ r) ∧
    (∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ fA fB : ℤ → ℝ, (∀ y ∈ IA, 0 ≤ fA y) → (∃ y ∈ IA, fA y = 0) →
      (∀ y ∈ IB, 0 ≤ fB y) → (∃ y ∈ IB, fB y = 0) →
      let q := respTilt μ k t x
      let L := k ^ 19
      IntegrableOn (fun c => |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω +
      c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω + c)
          ∂P)|) {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|} ∧
      ∫ c in {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|},
          |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
            (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω + c)
            ∂P)| ≤
        C * ((k : ℝ) ^ 20) ^ (-D)) := by
  exact @groupValue_crude_of_useful_of_inputs
    @layeredProfile_lower_tail_of_useful
    @scaleU_le_rpow_of_useful
    F _ hU P _ hP μ hμ ζ a hζ hζ' ha

/-- h:constant (pl:3049–3052): the lag difference is integrable and `𝓡(1) = (EΔ_d² − EΔ²)/(2d)`. -/
theorem responseFunctional_one_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty → ∀ fA fB : ℤ → ℝ,
      let q := respTilt μ k t x
      let L := k ^ 19
      let d := respShift μ k t
      let Δ := fun ω => groupValue L m q IA fA 0 ω - groupValue L m q IB fB 0 ω
      let Δd := fun ω => groupValue L m q IA fA d ω - groupValue L m q IB fB 0 ω
      Integrable (fun c => (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c)
      ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P)) ∧
      Integrable (fun ω => Δ ω ^ 2) P ∧ Integrable (fun ω => Δd ω ^ 2) P ∧
      ∫ ω, Δd ω ∂P = ∫ ω, Δ ω ∂P ∧
      (∀ c : ℝ, 0 ≤ c →
        (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P) =
        ∫ ω, (max (Δd ω - c) 0 - max (Δ ω - c) 0) ∂P) ∧
      (∀ c : ℝ, c < 0 →
        (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P) =
        ∫ ω, (max (c - Δd ω) 0 - max (c - Δ ω) 0) ∂P) ∧
      (1 ≤ d → responseFunctional P L m d q (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB (fun _ => 1) =
        ((∫ ω, Δd ω ^ 2 ∂P) - ∫ ω, Δ ω ^ 2 ∂P) / (2 * d)) := by
  exact @responseFunctional_one_of_useful_of_inputs
    @layeredProfile_attain_moments_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
