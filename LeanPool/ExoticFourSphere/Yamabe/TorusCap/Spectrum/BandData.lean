/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.SpectrumFiniteProjections
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TangentialTrace.Components
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FourierBlockData

/-!
# Block projections of physical trace splitting
-/

namespace ExoticFourSphere

namespace Yamabe.TorusCap
public noncomputable section

namespace Spectrum

variable {T F : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The projection onto the indicated spectral component of the block operator. -/
@[expose] def band [FiniteDimensional ℝ T] [FiniteDimensional ℝ F]
    (b : T →L[ℝ] T) (a : F →L[ℝ] F) (j : T →L[ℝ] F) (h : F →L[ℝ] T) :
    TangentialTrace.SpectralComponent → T →L[ℝ] T
  | .positive => spectralProjection b (Set.Ioi 0)
  | .negative => spectralProjection b (Set.Iio 0)
  | .low => h ∘L spectralProjection a {0} ∘L j
  | .longitudinal => spectralProjection b {0} - h ∘L spectralProjection a {0} ∘L j

end Spectrum

open Monopole Sobolev

/-- The trace spectral projection for the selected angles and Fourier mode. -/
@[expose] def TangentialTrace.projectionBand (t : TorusAngles) (s
  : TangentialTrace.SpectralComponent) (k) :=
  Spectrum.band (hessianBlock t k) (BoundaryFiber.hessianBlock t k)
    (CoefficientPair.map BoundaryFiber.ofTan) (CoefficientPair.map BoundaryFiber.tanL) s

end
end Yamabe.TorusCap

end ExoticFourSphere
