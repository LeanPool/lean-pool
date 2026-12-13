/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.CriticalPolymerMoments.Definitions.Plane

/-! Evaluation of the stochastic heat flow against two endpoint functions. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- `Z_{s,t}(f, g) = ∫ f(x) g(y) Z_{s,t}(dx, dy)` (§2.1). -/
def shfPairing {Ω : Type*} (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (s t : ℝ)
    (f g : Plane → ℝ) (ω : Ω) : ℝ :=
  ∫ p, f p.1 * g p.2 ∂(Z s t ω)

end Critical2DKPZ

end

end
