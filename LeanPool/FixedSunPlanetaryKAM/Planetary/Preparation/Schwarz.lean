/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Strip.Schwarz
public import LeanPool.FixedSunPlanetaryKAM.Planetary.MaximalStep.Basic

/-! # Higher-order Schwarz for planetary action vectors -/

@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology Nat
namespace KAM.Planetary

/-- hc-mean: higher order Schwarz on complex radial lines. -/
theorem p11_radial_schwarz {n k : ℕ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    {F : P11CVec n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hb : p11Bound (Metric.ball 0 r) F M)
    (hj : ∀ j < k, iteratedFDeriv ℂ j F 0 = 0) :
    ∀ z ∈ Metric.ball 0 r, ‖F z‖ ≤ M * (‖z‖ / r) ^ k :=
  p11_radial_schwarz_gen hr hF hb hj

end KAM.Planetary
