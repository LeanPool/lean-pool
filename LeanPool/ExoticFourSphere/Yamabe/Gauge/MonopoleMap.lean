/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.Configuration
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Operator

/-!
# Sobolev monopole equation

`Q B q m` is the nonlinear residual as a map of Sobolev spaces, of order `m+1` in the
input and order `m` in the output. See `ExoticFourSphere.Yamabe.Gauge.SobolevEquation` for
smoothness,
equivariance and
compact-perturbation results. Definitions can take junk values outside their valid domain.
-/

namespace ExoticFourSphere

public noncomputable section


namespace Yamabe.Gauge
open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Monopole map on Sobolev configurations. -/
def monopoleMap (B : Bundle X SpinGaugeGroup) (q : Equation X) (m : ℕ)
    (x : ConfigurationSpace B (m + 1)) : OutputSpace B m :=
  B.equationTarget.toSobolev m (q.operator B (configuration x))

omit [FiniteDimensional ℝ E] in
theorem Q_def (B : Bundle X SpinGaugeGroup) (q : Equation X) (m : ℕ)
    (x : ConfigurationSpace B (m + 1)) :
    monopoleMap B q m x = B.equationTarget.toSobolev m (q.operator B (configuration x)) := by rfl

end Yamabe.Gauge

end

end ExoticFourSphere
