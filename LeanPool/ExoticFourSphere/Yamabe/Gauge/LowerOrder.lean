/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.MonopoleMap
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Linearization

namespace OAI

/-!
# Lower-order part of monopole map

The difference of the nonlinear equation from a linear principal part. This maps
Sobolev spaces of order `m` to the _same_ order. Importantly the principal part is
always computed on deviations from the canonical reference configuration (as in
`configuration`), but is twisted by an arbitrary auxiliary connection `A` (usually smooth).
-/

public noncomputable section

set_option autoImplicit false

namespace Yamabe.Gauge
open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lower-order part of the monopole map, on raw deviations from the reference configuration. -/
@[expose]
def lowerOrder (B : Bundle X SpinGaugeGroup) (q : Equation X)
    (A : Connection X AdjointGaugeGroup) (z : Configuration X) : Output X :=
  q.operator B (referenceConfig B + z) - principalOp B q.solderForm A z

/-- Lower-order part of the monopole map, on Sobolev spaces. -/
def sobolevLowerOrder (B : Bundle X SpinGaugeGroup) (q : Equation X)
    (A : Connection X AdjointGaugeGroup) (m : ℕ) (x : ConfigurationSpace B m) : OutputSpace B m :=
  B.equationTarget.toSobolev m (lowerOrder B q A x)

omit [FiniteDimensional ℝ E] in
theorem Rest_def (B : Bundle X SpinGaugeGroup) (q : Equation X)
    (A : Connection X AdjointGaugeGroup) (m : ℕ) (x : ConfigurationSpace B m) :
    sobolevLowerOrder B q A m x = B.equationTarget.toSobolev m (lowerOrder B q A x) := by rfl

end Yamabe.Gauge

end

end OAI
