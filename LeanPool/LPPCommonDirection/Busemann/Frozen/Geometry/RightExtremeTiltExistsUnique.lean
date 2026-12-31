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
public import LeanPool.LPPCommonDirection.Busemann.Geometry.RightExtremeTilt

/-! # Right extreme tilt exists unique -/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann

/-- For a concave homogeneous shape, the negative right extreme support at
an interior direction is uniquely determined by the greatest first tilt
coordinate. Its identification with JR arXiv:1810.03580v3's right one-sided
gradient (Section 2.3; Lemma 4.7(c)) is a required source proof. -/
theorem exists_unique_right_extreme_tilt
    (g : Quadrant → ℝ)
    (hconc : ∀ (x y : Quadrant) (r s : ℝ≥0), r + s = 1 →
      (r : ℝ) * g x + (s : ℝ) * g y ≤ g (r • x + s • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant),
      g (c • z) = (c : ℝ) * g z)
    (ξ : InteriorDirection) :
    ∃! h : SupportTilt g,
      SupportsAt g ξ h.val ∧
      ∀ k : SupportTilt g,
        SupportsAt g ξ k.val → k.val.1 ≤ h.val.1 := by
  exact LPP.Busemann.Proof.exists_unique_right_extreme_tilt g hconc hhom ξ

end LPP.Busemann
