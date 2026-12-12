/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AnalyticMinimizers.CalculusOfVariations.LocalMinimizer.Analytic
meta import LeanPoolLinters.Challenge

/-! # Analytic regularity of scalar energy minimizers -/

challenge_pair

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.CalculusOfVariations
open scoped Sobolev Gradient

public theorem problem_exists_analytic_of_isLocalMinimizerOn :
    ∀ {n : ℕ} {Ω : Set (ℝ^n)} {F u : ℝ^n → ℝ} {θ Λ : ℝ},
      IsOpen Ω → AnalyticOnNhd ℝ F univ → 0 < θ →
        (∀ p ξ, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) p ξ ξ) →
        (∀ p ξ, fderiv ℝ (fderiv ℝ F) p ξ ξ ≤ Λ * ‖ξ‖ ^ 2) →
        IsLocallyWkpOn 1 2 Ω u → IsLocalMinimizerOn F Ω u →
        ∃ v : ℝ^n → ℝ, AnalyticOnNhd ℝ v Ω ∧ v =ᵐ[volume.restrict Ω] u ∧
          ∀ x ∈ Ω, PDE.divergence (fun y ↦ ∇ F (∇ v y)) x = 0 :=
  PDE.CalculusOfVariations.exists_analytic_of_isLocalMinimizerOn

public theorem problem_exists_analytic_minimizer_prescribed_boundary :
    ∀ {n : ℕ} {Ω : Set (ℝ^n)} {F : ℝ^n → ℝ} {θ Λ : ℝ},
      IsOpen Ω → Bornology.IsBounded Ω → AnalyticOnNhd ℝ F univ → 0 < θ →
        (∀ p ξ, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) p ξ ξ) →
        (∀ p ξ, fderiv ℝ (fderiv ℝ F) p ξ ξ ≤ Λ * ‖ξ‖ ^ 2) →
        ∀ g : H¹(Ω),
          ∃ U : H¹(Ω), U - g ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
            (∀ W : H¹(Ω), W - g ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) →
              (∫ x, F (∇ U x) ∂domainMeasure n Ω) ≤ ∫ x, F (∇ W x) ∂domainMeasure n Ω) ∧
            ∃ v : ℝ^n → ℝ, AnalyticOnNhd ℝ v Ω ∧
              v =ᵐ[volume.restrict Ω] baseRepresentative U ∧
              ∀ x ∈ Ω, PDE.divergence (fun y ↦ ∇ F (∇ v y)) x = 0 :=
  PDE.CalculusOfVariations.exists_analytic_minimizer_prescribed_boundary
