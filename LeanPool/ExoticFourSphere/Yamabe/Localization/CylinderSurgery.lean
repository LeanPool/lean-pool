/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.Localization.EnergyHypotheses

/-!
# Localization: Cylinder Surgery
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

/-- Geometric input on the exterior of a stage for localized estimates. -/
structure Surgery (s : CountTransfer) (b : HybridGeometry s.exterior) (A C ε e t : ℝ) : Prop where
  compatible : s.Compatible
  good : b.Regular s.exteriorOrientation
  bound : b.Bound A C
  strong : b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e
  associatedEquation : b.AssociatedEquation s.exteriorOrientation s.exteriorBundle.bundle
    s.exteriorEquation A t
  clean : ∀ x ∈ s.exteriorCollar.range, b.σ x = 0
  clamp : s.clamp = fun _ z => Energy.regularOrbitIntegral b s.exteriorEquation z - ε

end Yamabe.Localization.Seam

end

end

end ExoticFourSphere
