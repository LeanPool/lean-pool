/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Uhlenbeck.LocalCompactnessDefs
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold

/-! # Energy concentration threshold -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Uhlenbeck.Compactness

open Manifolds Monopole Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

venues X E
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Concentration threshold for augmented systems with probe representation ρ. -/
abbrev ε (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) := LocalCompactness.eps ρ

/-- Concentration threshold without probe. -/
abbrev threshold := ε (SmoothGroupHom.trivialGL SpinGaugeGroup ℝ)

/-- Integral of squared norm of the anti-self-dual curvature components.
This is twice the 2-form ASD energy. -/
abbrev energy (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X) (K : Set X)
  : ℝ :=
  ∫ x in K, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure

end Yamabe.Uhlenbeck.Compactness

end

end

end ExoticFourSphere
