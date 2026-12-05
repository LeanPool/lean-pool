/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.SurfaceCornerProfileData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Klein.BasicDefinitions
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Conversion of a pants end to a cusp

Modify the hyperbolic geodesic collar within a fixed width in momentum,
through profiles of exactly zero weighted torsion. The partner function `V`
interpolates monotonically between the pin inner end and hyperbolic outer end;
this ensures positivity of `U=V'/p`. All profiles agree exactly on overlap zones.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ProductGeometry

/-- Convert width defined by `1/128`. -/
def convertWidth : ℝ := 1/128

namespace Converted

/-- Cutoff defined by `Real.smoothTransition (p^2 / convertWidth^2 - 2)`. -/
def cutoff (p : ℝ) : ℝ := Real.smoothTransition (p^2 / convertWidth^2 - 2)

/-- Delta v defined by `cutoff p * (hyperV Klein.C p - Real.log p)`. -/
def deltaV (p : ℝ) : ℝ := cutoff p * (hyperV Klein.C p - Real.log p)

/-- The derivative given by `deriv deltaV p / p`. -/
def deltaU (p : ℝ) : ℝ := deriv deltaV p / p

/--
The `U` construction is
`(if 0 < s then ToricCorner.ExceptionalProfile.U s p else (p^2)⁻¹) + deltaU p`.
-/
def U (s p : ℝ) : ℝ := (if 0 < s then ToricCorner.ExceptionalProfile.U s p else (p^2)⁻¹) + deltaU p

/--
The `V` construction is
`(if 0 < s then ToricCorner.ExceptionalProfile.V s p else Real.log p) + deltaV p`.
-/
def V (s p : ℝ) : ℝ := (if 0 < s then ToricCorner.ExceptionalProfile.V s p else Real.log p)
  + deltaV p

end Converted

/-- Convert between hyperbolic outside `2*convertWidth` and pin inside
`convertWidth` (or cusp for `s ≤ 0`). Valid for `s < convertWidth` and
either `s>0` or `p≠0`. -/
def converted (s p : ℝ) : SurfaceCalibration (ℝ×ℝ) := profile (Converted.U s) (Converted.V s) p

end Yamabe.Surgery.ProductGeometry

end

end

end ExoticFourSphere
