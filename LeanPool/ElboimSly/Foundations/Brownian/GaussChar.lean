/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import LeanPool.ElboimSly.Foundations.Brownian.Defs

/-!
# Gaussian-process characterization: the "only if" direction

Gaussian-process characterization ("only if" direction; the "if" direction is
`isStandardBrownianMotion_of_gaussian` in `Existence.lean`).

A standard `d`-dimensional Brownian motion gives a Gaussian process indexed by
`Σ _ : Fin d, ℝ≥0`, centred, with covariance `δ_{ij} min(s,t)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ElboimSly.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

open TauCeti.Probability

/-- The coordinate pre-Brownian process underlying a standard Brownian motion. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.toPreBrownianVector
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) :
    IsPreBrownianVector (fun i t ω => B t ω i) P :=
  ⟨hB.isPreBrownianReal, hB.iIndepFun⟩

/-- Add pointwise measurability, continuity and the initial value to the coordinate process. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.of_preBrownianVector
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsPreBrownianVector (fun i t ω => B t ω i) P)
    (hmeas : ∀ t, Measurable (B t))
    (hpath : ∀ ω, Continuous (fun t => B t ω) ∧ B 0 ω = 0) :
    IsStandardBrownianMotion d B P :=
  ⟨hmeas, hpath, hB.isPreBrownianReal, hB.iIndepFun⟩

/-- Gaussian-process characterization (Gaussian part of "only if"). -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.isGaussianProcess
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) :
    IsGaussianProcess (fun (p : Σ _ : Fin d, ℝ≥0) ω => B p.2 ω p.1) P :=
  hB.toPreBrownianVector.isGaussianProcess.comp_right
    fun (p : Σ _ : Fin d, ℝ≥0) => (p.1, p.2)

/-- Gaussian-process characterization (mean part of "only if"). -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.integral_eval
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (p : Σ _ : Fin d, ℝ≥0) :
    ∫ ω, B p.2 ω p.1 ∂P = 0 :=
  hB.toPreBrownianVector.integral_eval p.1 p.2

/-- Gaussian-process characterization (covariance part of "only if"). -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.covariance_eval
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (p q : Σ _ : Fin d, ℝ≥0) :
    cov[fun ω => B p.2 ω p.1, fun ω => B q.2 ω q.1; P] =
      if p.1 = q.1 then ((min p.2 q.2 : ℝ≥0) : ℝ) else 0 :=
  hB.toPreBrownianVector.covariance_fun_eval p.1 q.1 p.2 q.2

end ElboimSly.Brownian
