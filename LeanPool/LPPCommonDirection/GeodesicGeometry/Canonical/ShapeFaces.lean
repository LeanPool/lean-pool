/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeGeometry
public import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeShapeIdentification
public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
public import LeanPool.LPPCommonDirection.Martin2004.Shape.MartinShapeExpectedRate
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentLowerTail
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentTail

/-!
# Shape moments and direction-face intervals

The absolute-moment assumption yields the separate moment bounds and identifies the given shape
with the expected-rate shape. The union of its one-sided support faces is an interval with
interior endpoints, as in Section 2.1 of arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The moment assumption (1.1) of arXiv:1908.09040v3 supplies the negative and
positive split-moment hypotheses used by the weak-moment results. -/
theorem absolute_moment_above_two_split_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : HasAbsoluteMomentAbove μ 2) :
    HasNegativePartMomentAbove μ 1 ∧ HasPositivePartMomentAbove μ 2 := by
  rcases hmoment with ⟨p, hp, habsolute⟩
  have hparts :=
    ProbabilityBasics.negative_moment_and_positive_tail_of_absolute_moment μ hp habsolute
  have hp0 : 0 < p := by linarith only [hp]
  -- The positive-part moment is bounded by the given absolute moment.
  have hpositiveMoment :
      (∫⁻ t, ENNReal.ofReal ((max t 0) ^ p) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ habsolute
    apply lintegral_mono
    intro t
    have hpart : 0 ≤ max t 0 := le_max_right t 0
    have habs : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpart habs hp0.le)
  exact ⟨hparts.1, ⟨p, hp, hpositiveMoment⟩⟩

/-- Under the moment assumption (1.1) of arXiv:1908.09040v3, identify the given shape
function `g` with the expected-rate shape. This is an integrability supplement to (2.2). -/
theorem expected_rate_shape_of_shape_function
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    LPPDifferentiability.IsExpectedRateShape μ g := by
  rcases hmoment with ⟨p, hp, habsolute⟩
  -- The absolute moment supplies both square-root tail bounds.
  have hnegative :=
    ProbabilityBasics.integrated_sqrt_lower_tail_lt_top_of_absolute_moment
      μ hp habsolute
  have hpositive :=
    (ProbabilityBasics.negative_moment_and_positive_tail_of_absolute_moment
      μ hp habsolute).2
  exact LPPDifferentiability.Martin.martin_shape_tendsto_expected_rate
    μ hnegative hpositive g hShape

/-- The union of the two support faces has interior endpoints and is exactly the interval
between them (Section 2.1 of arXiv:1908.09040v3), with no differentiability premise. This
supports the use of the face interval in Theorem A.4(e). -/
theorem exists_directionFaceInterval_endpoint_maps
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    ∃ left right : InteriorDirection → InteriorDirection,
      ∀ ξ η : InteriorDirection,
        η ∈ directionFaceInterval μ g hShape ξ ↔
          (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
  classical
  -- Identify the given shape as the expected-rate shape without replacing `g`.
  have hRate := expected_rate_shape_of_shape_function μ hmoment g hShape
  -- The moment bounds give endpoint maps for the extreme support faces.
  obtain ⟨hL, hR, left, right, hExtrema, hInterval⟩ :=
    LPP.Busemann.exists_native_extreme_tilts_and_face_endpoints
      μ hμ hmoment g hRate
  let selectedLeft : InteriorDirection → SupportTilt g :=
    fun ξ => oneSidedSupportTilt μ g hShape ξ false
  let selectedRight : InteriorDirection → SupportTilt g :=
    fun ξ => oneSidedSupportTilt μ g hShape ξ true
  -- Both selector pairs are the coordinate extremes among supports at each direction.
  have hSelectedExtrema : ∀ ξ : InteriorDirection,
      SupportsAt g ξ (selectedLeft ξ).val ∧ SupportsAt g ξ (selectedRight ξ).val ∧
        ∀ h : SupportTilt g, SupportsAt g ξ h.val →
          (selectedLeft ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (selectedRight ξ).val.1 := by
    intro ξ
    have h := oneSidedSupportTilt_supports_and_extreme μ g hShape
    change ∀ ξ : InteriorDirection,
      SupportsAt g ξ (oneSidedSupportTilt μ g hShape ξ false).val ∧
      SupportsAt g ξ (oneSidedSupportTilt μ g hShape ξ true).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (oneSidedSupportTilt μ g hShape ξ false).val.1 ≤ h.val.1 ∧
          h.val.1 ≤ (oneSidedSupportTilt μ g hShape ξ true).val.1 at h
    simpa [selectedLeft, selectedRight] using h ξ
  have hGeometry :=
    LPPDifferentiability.expected_rate_shape_geometry_of_absolute_moment
      μ g hmoment hRate
  have hSelectorEq := LPP.Busemann.extreme_support_selectors_eq
    g hGeometry.2.1 hL hR selectedLeft selectedRight hExtrema hSelectedExtrema
  have hLeftEq (ξ : InteriorDirection) :
      hL ξ = oneSidedSupportTilt μ g hShape ξ false :=
    congrFun hSelectorEq.1 ξ
  have hRightEq (ξ : InteriorDirection) :
      hR ξ = oneSidedSupportTilt μ g hShape ξ true :=
    congrFun hSelectorEq.2 ξ
  refine ⟨left, right, ?_⟩
  intro ξ η
  -- Identify the support-face union with `directionFaceInterval`.
  change η ∈ supportFacesUnion g
      (oneSidedSupportTilt μ g hShape ξ false)
      (oneSidedSupportTilt μ g hShape ξ true) ↔
    (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1
  rw [← hLeftEq ξ, ← hRightEq ξ]
  exact hInterval ξ η

end LPP.GeodesicGeometry
