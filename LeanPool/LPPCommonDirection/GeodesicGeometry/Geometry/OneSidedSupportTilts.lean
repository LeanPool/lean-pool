/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.OneSidedSupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace
public import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseDifferentiabilityTilts
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Extreme one-sided support tilts

The negative one-sided shape gradients are the extreme supporting tilts at each direction.
Differentiability identifies these tilts, including at contact points, using the face geometry
of Section 2.1 of arXiv:1908.09040v3. These facts support Theorem A.4(e).
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann

namespace LPP.GeodesicGeometry

/-- The one-sided support tilts support the shape, with extreme first coordinates
among all supports at the direction. This is the concave support geometry behind
the one-sided gradients in Section 2.1 of arXiv:1908.09040v3. -/
theorem oneSidedSupportTilt_supports_and_extreme
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    let tilt := oneSidedSupportTilt μ g hShape
    ∀ ξ : InteriorDirection,
      SupportsAt g ξ (tilt ξ false).val ∧
      SupportsAt g ξ (tilt ξ true).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (tilt ξ false).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (tilt ξ true).val.1 := by
  intro tilt ξ
  -- The one-sided gradients are the coordinate extremes among supporting tilts.
  have hExtreme := coordinate_extreme_tilts_support_and_order g
    hShape.2.2.1 hShape.2.1 ξ
  have hLeft : SupportsAt g ξ (tilt ξ false).val := by
    simpa only [tilt, oneSidedSupportTilt] using hExtreme.1
  have hRight : SupportsAt g ξ (tilt ξ true).val := by
    simpa only [tilt, oneSidedSupportTilt] using hExtreme.2.1
  refine ⟨hLeft, hRight, ?_⟩
  intro h hh
  simpa only [tilt, oneSidedSupportTilt] using hExtreme.2.2 h.val hh

/-- At a differentiable direction the one-sided support tilts agree, since every
support equals the negative gradient; see Section 2.1 of arXiv:1908.09040v3. -/
theorem oneSidedSupportTilt_eq_of_differentiable
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    let tilt := oneSidedSupportTilt μ g hShape
    ∀ ξ : InteriorDirection,
      DifferentiableAt ℝ (quadrantExtension g)
        (quadrantInclusion ξ.val) →
      tilt ξ false = tilt ξ true := by
  intro tilt ξ hdiff
  -- Identify each supporting tilt with the same ambient negative gradient.
  have hsupports := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
  have hfalse := supporting_tilt_eq_negative_fderiv g hShape.2.2.1 hShape.2.1
    ξ hdiff (tilt ξ false) hsupports.1
  have htrue := supporting_tilt_eq_negative_fderiv g hShape.2.2.1 hShape.2.1
    ξ hdiff (tilt ξ true) hsupports.2.1
  apply Subtype.ext
  exact hfalse.trans htrue.symm

/-- At a differentiable interior contact point, a touching support tilt equals either
one-sided tilt there. This uses the support-face definition and differentiability in
Section 2.1 of arXiv:1908.09040v3 and supports Theorem A.4(e). -/
theorem oneSidedSupportTilt_eq_at_differentiable_face_point
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    let tilt := oneSidedSupportTilt μ g hShape
    ∀ (ξ η : InteriorDirection) (sign otherSign : Bool),
      DifferentiableAt ℝ (quadrantExtension g)
        (quadrantInclusion η.val) →
      η ∈ supportFace g (tilt ξ sign) →
      tilt ξ sign = tilt η otherSign := by
  intro tilt ξ η sign otherSign hdiff hcontact
  -- Membership in the face makes the first tilt a support at the contact point.
  change SupportsAt g η (tilt ξ sign).val at hcontact
  have hcontactSupport := hcontact
  have hηsupports := oneSidedSupportTilt_supports_and_extreme μ g hShape η
  have hotherSupport : SupportsAt g η (tilt η otherSign).val := by
    cases otherSign
    · exact hηsupports.1
    · exact hηsupports.2.1
  -- Differentiability identifies both supports with the same gradient.
  have hcontactGradient := supporting_tilt_eq_negative_fderiv g
    hShape.2.2.1 hShape.2.1 η hdiff (tilt ξ sign) hcontactSupport
  have hotherGradient := supporting_tilt_eq_negative_fderiv g
    hShape.2.2.1 hShape.2.1 η hdiff (tilt η otherSign) hotherSupport
  apply Subtype.ext
  exact hcontactGradient.trans hotherGradient.symm

end LPP.GeodesicGeometry
