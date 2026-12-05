/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.ShearCylinder
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Alternating.Forms

/-! # Standard forms on the cylinder -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry

open Manifolds

namespace Cyl

/-- The value of `Alternating.of1 (ContinuousLinearMap.fst ℝ ℝ ℝ)`. -/
def dp : Alternating (ℝ×ℝ) ℝ 1 := Alternating.of1 (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The value of `Alternating.of1 (ContinuousLinearMap.snd ℝ ℝ ℝ)`. -/
def dt : Alternating (ℝ×ℝ) ℝ 1 := Alternating.of1 (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Area defined by `Alternating.scalarWedge dp dt`. -/
def area : Alternating (ℝ×ℝ) ℝ 2 := Alternating.scalarWedge dp dt

end Cyl

end Yamabe.Surgery.ProductGeometry

end

end

end ExoticFourSphere
