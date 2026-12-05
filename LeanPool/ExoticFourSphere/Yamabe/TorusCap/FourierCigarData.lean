/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FullTrace.Identities
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TraceDecomposition
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FourierGradient

/-!
Lifts from the tangential trace to the full incoming trace, and the soft
transverse connection projection for cap-boundary duality.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole

namespace FullTrace

/--
The lift plus obtained by composing
`plus t ∘L ofTan ∘L (1 + 1 - TangentialTrace.projection t .positive)`.
-/
def liftPlus (t : TorusAngles) : TangentialTrace →L[ℝ] FullTrace :=
  plus t ∘L ofTan ∘L (1 + 1 - TangentialTrace.projection t .positive)

/--
The lift minus obtained by composing
`minus t ∘L ofTan ∘L (1 + 1 - TangentialTrace.projection t .negative)`.
-/
def liftMinus (t : TorusAngles) : TangentialTrace →L[ℝ] FullTrace :=
  minus t ∘L ofTan ∘L (1 + 1 - TangentialTrace.projection t .negative)

/-- Soft transverse connection projection in the full trace. -/
def lowModeZ (t : TorusAngles) : FullTrace →L[ℝ] FullTrace :=
  ofTan ∘L TangentialTrace.ofZ t ∘L TangentialTrace.transverseProjection t ∘L tan

end FullTrace
end Yamabe.TorusCap

end

end ExoticFourSphere
