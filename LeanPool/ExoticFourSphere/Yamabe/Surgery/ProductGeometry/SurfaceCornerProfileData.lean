/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.SurfaceProfileData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.ExceptionalProfile

/-!
# Product Geometry: Surface Corner Profile Data
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ProductGeometry

/-- Pinched collar at scale `s`, coinciding with a cusp above the pin. -/
def pinchedCollar (s p : ℝ) : SurfaceCalibration (ℝ×ℝ) :=
    profile (ToricCorner.ExceptionalProfile.U s) (ToricCorner.ExceptionalProfile.V s) p

end Yamabe.Surgery.ProductGeometry

end

end

end ExoticFourSphere
