/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FullTrace.Identities
public import LeanPool.ExoticFourSphere.Yamabe.Boundary.PoissonRate
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.SpectralDecomposition

/-!
# Boundary spectral projections and normalized principal symbol
-/

namespace ExoticFourSphere

namespace Yamabe.TorusCap
public noncomputable section

open Yamabe Monopole Manifolds Gauge Boundary
open scoped RealInnerProductSpace

open scoped Topology ContDiff

namespace FullTrace

lemma isCompact_bhat_plus (t : TorusAngles) :
    IsCompactOperator ((1 - bhat BoundaryFiber.sym (gaugeOrder + 1)
      : FullTrace →L[ℝ] FullTrace) ∘L plus t) :=
  (SpectralAnalysis.isCompact_bhat_plus t)

lemma isCompact_bhat_minus (t : TorusAngles) :
    IsCompactOperator ((1 + bhat BoundaryFiber.sym (gaugeOrder + 1)
      : FullTrace →L[ℝ] FullTrace) ∘L minus t) :=
  (SpectralAnalysis.isCompact_bhat_minus t)

end FullTrace

end
end Yamabe.TorusCap

end ExoticFourSphere
