/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateShape
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportsAt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFacesUnion
public import LeanPool.LPPCommonDirection.Busemann.Geometry.RightFaceEndpoint

/-!
# Right face endpoint exists unique

Under the native nonconstant finite-moment law, the right endpoint of the union of the two
extreme support faces exists uniquely in the interior.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann

/-- Under the native nonconstant finite-moment law, the right endpoint of
the union of the two extreme support faces exists uniquely in the interior.
The boundary-interiority proof is required by GRS arXiv:1510.00860v2,
(2.6)-(2.8); it is not an extra premise. -/
theorem exists_unique_right_face_endpoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ) < ∞)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (ξ : InteriorDirection) :
    ∃! right : InteriorDirection,
      ∃ hMinus hPlus : SupportTilt g,
        SupportsAt g ξ hMinus.val ∧ SupportsAt g ξ hPlus.val ∧
        (∀ k : SupportTilt g, SupportsAt g ξ k.val →
          hMinus.val.1 ≤ k.val.1 ∧ k.val.1 ≤ hPlus.val.1) ∧
        right ∈ supportFacesUnion g hMinus hPlus ∧
        ∀ ζ ∈ supportFacesUnion g hMinus hPlus,
          (ζ.val.1 : ℝ) ≤ (right.val.1 : ℝ) := by
  exact LPP.Busemann.Proof.exists_unique_right_face_endpoint μ hmoment hnonconstant g hg ξ

end LPP.Busemann
