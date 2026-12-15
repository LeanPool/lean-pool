/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.SurfaceConvertedData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.CollarData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.GeometryData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.SurfaceModel
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts

/-!
# Pants surfaces
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry

open Manifolds

/-- The unmodified geodesic recipe. -/
def pantsHyper (x : Pants) : SurfaceCalibration (ℝ×ℝ) :=
  SurfaceCalibration.flat (Pants.metric x) (Pants.area x) 1 0

open Classical in
/-- The static (unpinned) core interior recipe, with all cuff ends
converted from hyperbolic to exact cusps through weighted profiles. -/
def pantsStatic (x : Pants) : SurfaceCalibration (ℝ×ℝ) :=
  if h : ∃ i, x ∈ Pants.band i then
    SurfaceCalibration.pull (diff (Pants.inverseCollar h.choose) x) (converted 0 x.boundary)
  else pantsHyper x

end Yamabe.Surgery.ProductGeometry

end

end

end ExoticFourSphere
