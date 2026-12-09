/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon007Certificate
public import LeanPool.KleinGordonDerivation.Core.KleinGordon009SchrodingerOperator

/-! # Joint Klein-Gordon and Schrodinger certificate -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section
open Filter
open scoped Topology

/-!
The cumulative certificate keeps the two limits in their logical order:

1. the Paper 45 v40.5 action is varied and linearized on the selected
   transverse branch;
2. its controlled long-wave readout gives the free Klein--Gordon operator;
3. the positive-frequency branch is rest-phase removed and scaled at low
   momentum;
4. its finite mode sums converge pointwise to waves satisfying the free
   Schrödinger operator.

No independent Klein--Gordon mass shell or Schrödinger dispersion is assumed.
-/
/-- Cumulative certificate linking the v40.5 scalar tangent first to
Klein--Gordon and then to its positive-frequency Schrödinger limit. -/
structure V405KleinGordonSchrodingerCertificate : Prop where
  /-- Previously established Klein--Gordon certificate. -/
  kleinGordon : V405KleinGordonCertificate
  /-- Positive branch inherited from the action-derived dispersion. -/
  positiveFrequency : ∀ k,
    v405PositiveFrequency k = Real.sqrt (square chi0 + modeKineticSq k)
  /-- Exact rest-envelope decomposition into leading term and remainder. -/
  restEnvelopeExact : ∀ k,
    v405RestEnvelopeFrequency k =
      schrodingerEnergyFromQ (modeKineticSq k) +
        schrodingerRemainderFromQ (modeKineticSq k)
  /-- Explicit bound on the low-momentum remainder. -/
  restEnvelopeError : ∀ k,
    |v405RestEnvelopeFrequency k - schrodingerEnergyFromQ (modeKineticSq k)| ≤
      modeKineticSq k ^ 2 / (8 * chi0 ^ 3)
  /-- Scaled rest-envelope symbol converges to the Schrödinger symbol. -/
  scaledSymbolLimit : ∀ k,
    Tendsto (fun h => scaledEnvelopeFrequency h k) (𝓝[≠] 0)
      (𝓝 (schrodingerSymbol k))
  /-- Finite scaled envelope sums converge pointwise to Schrödinger sums. -/
  scaledWaveLimit : ∀ ms t x y z,
    Tendsto (fun h => scaledEnvelopeWaveSum h ms t x y z) (𝓝[≠] 0)
      (𝓝 (schrodingerWaveSum ms t x y z))
  /-- Native Schrödinger Laplacian coefficient. -/
  coefficient : speedSq / (2 * chi0) = 6 / 19
  /-- Limiting finite sums solve the abstract Schrödinger operator. -/
  schrodingerOperatorIdentity : ∀ ms t x y z,
    schrodingerOperator (schrodingerWaveSum ms) t x y z = 0
  /-- Limiting finite sums solve the explicit native-unit equation. -/
  nativeSchrodingerEquation : ∀ ms t x y z,
    Complex.I * deriv (fun a => schrodingerWaveSum ms a x y z) t +
      (6 / 19 : ℝ) * complexLaplacian (schrodingerWaveSum ms) t x y z = 0

theorem v405_yields_klein_gordon_and_schrodinger :
    V405KleinGordonSchrodingerCertificate :=
  { kleinGordon := v405_yields_klein_gordon
    positiveFrequency := v405_positive_frequency_from_action
    restEnvelopeExact := v405_rest_envelope_exact
    restEnvelopeError := v405_rest_envelope_error
    scaledSymbolLimit := scaled_envelope_tends_to_schrodinger
    scaledWaveLimit := scaled_envelope_wave_sum_limit
    coefficient := schrodinger_coefficient_native
    schrodingerOperatorIdentity := finite_schrodinger_waves_solve_operator
    nativeSchrodingerEquation := finite_schrodinger_waves_solve_native_equation }

end
end KleinGordonFormal
