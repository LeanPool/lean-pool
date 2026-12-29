/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.OneSidedSupportTilt
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseDifferentiabilityTilts
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts

/-!
# Supporting tilts and the shape gradient

At an interior differentiability direction, every supporting tilt equals the negative shape
gradient. Equality of tilts is equivalent to equality of the gradient maps, as used in Lemma 3.2
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal

namespace LPP.NoThreeGeodesics

/--
A supporting tilt at a differentiable direction equals its direction tilt under the shape's
concavity and homogeneity assumptions. This is the supergradient identification
before `eq:app-dirindex` in Appendix A, in the proof of Theorems 3.4 and 3.5.
-/
theorem support_tilt_eq_directionTilt
    (g : DifferentiableShape)
    (hconc : ∀ (x y : Quadrant) (a b : ℝ≥0), a + b = 1 →
      (a : ℝ) * g.val x + (b : ℝ) * g.val y ≤ g.val (a • x + b • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g.val (c • z) = (c : ℝ) * g.val z)
    (ξ : Direction) (h : SupportTilt g.val)
    (hh : SupportsAt g.val ξ h.val) :
    h.val = directionTilt g ξ := by
  -- Differentiability puts the given direction in the domain of the support identity.
  have hdiff : DifferentiableAt ℝ (quadrantExtension g.val)
      (quadrantInclusion ξ.val) := by
    apply g.property
    · exact_mod_cast ξ.property.1
    · exact_mod_cast ξ.property.2.1
  have hid := supporting_tilt_eq_negative_fderiv
    g.val hconc hhom ξ hdiff h hh
  simpa [directionTilt, shapeGradient] using hid

/--
Either one-sided support tilt is the direction tilt at an interior differentiability point.
This is the supergradient identification before `eq:app-dirindex` in Appendix A,
in the proof of Theorems 3.4 and 3.5.
-/
theorem oneSidedSupportTilt_val_eq_directionTilt
    (μ : Measure ℝ)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (plusBranch : Bool) :
    (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ plusBranch).val =
      directionTilt g ξ := by
  -- The one-sided construction supplies a support for either branch choice.
  have hSupports := GeodesicGeometry.oneSidedSupportTilt_supports_and_extreme
    μ g.val hShape ξ
  have hSupport : SupportsAt g.val ξ
      (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ plusBranch).val := by
    cases plusBranch with
    | false => exact hSupports.1
    | true => exact hSupports.2.1
  exact support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1 ξ
    (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ plusBranch) hSupport

/--
Equality of direction tilts is equivalent to equality of the full gradient linear maps
(`eq:face`).
-/
theorem directionTilt_eq_iff_shapeGradient_eq
    (g : DifferentiableShape) (ξ ζ : Direction) :
    directionTilt g ξ = directionTilt g ζ ↔
      shapeGradient g ξ = shapeGradient g ζ := by
  constructor
  · intro htilt
    apply ContinuousLinearMap.ext
    intro v
    have hfirst : shapeGradient g ξ (1, 0) = shapeGradient g ζ (1, 0) := by
      have h := congrArg Prod.fst htilt
      change -shapeGradient g ξ (1, 0) = -shapeGradient g ζ (1, 0) at h
      linarith
    have hsecond : shapeGradient g ξ (0, 1) = shapeGradient g ζ (0, 1) := by
      have h := congrArg Prod.snd htilt
      change -shapeGradient g ξ (0, 1) = -shapeGradient g ζ (0, 1) at h
      linarith
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by
      apply Prod.ext <;> simp
    calc
      shapeGradient g ξ v =
          shapeGradient g ξ (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg _ hv
      _ = v.1 * shapeGradient g ξ (1, 0) +
          v.2 * shapeGradient g ξ (0, 1) := by
            simp only [map_add, map_smul, smul_eq_mul]
      _ = v.1 * shapeGradient g ζ (1, 0) +
          v.2 * shapeGradient g ζ (0, 1) := by rw [hfirst, hsecond]
      _ = shapeGradient g ζ (v.1 • (1, 0) + v.2 • (0, 1)) := by
            simp only [map_add, map_smul, smul_eq_mul]
      _ = shapeGradient g ζ v := congrArg _ hv.symm
  · intro hgradient
    simp only [directionTilt, hgradient]

end LPP.NoThreeGeodesics
