/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ArcTorus.RestorationBand
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockGeometry.Compatibility
import LeanPool.ExoticFourSphere.Yamabe.Surgery.ArcTorus.UniformRestoration

/-!
# Arc Torus: Restoration
-/

namespace ExoticFourSphere

namespace Yamabe.Surgery.ArcTorus
open Filter

/-- Pre-twist block geometry with the exact hyperbolic arc band restored. -/
public theorem exists_restored :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η →
    ∃ S : ℝ, 100 ≤ S ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ radius : ℝ, 0 < radius ∧
      ∀ᶠ R in atTop, ∃ w, BlockGeometry.UniformBounds B C η S R radius w ∧ PostBand S R w :=
  Restoration.exists_restored_calibration

end Yamabe.Surgery.ArcTorus

end ExoticFourSphere
