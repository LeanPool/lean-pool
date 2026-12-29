/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportOrder
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Countably many distinct one-sided support tilts

Directions with distinct one-sided support tilts determine disjoint open intervals of first
coordinates. There are only countably many such directions. They supply the exceptional part of
the reference set in the proof of Theorem 4.3 of arXiv:1510.00860v1, supporting Theorem A.4(a)
of arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.GeodesicGeometry

/-- Interior directions where the extreme one-sided support tilts have different first
coordinates. These are the nondifferentiability directions included in the reference set
in the proof of Theorem 4.3 of arXiv:1510.00860v1. -/
def exceptionalExtremeTiltDirections
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    Set InteriorDirection :=
  {ξ | (oneSidedSupportTilt μ g hShape ξ false).val.1 <
    (oneSidedSupportTilt μ g hShape ξ true).val.1}

/-- Directions where the extreme one-sided support tilts differ form a countable set.
This supplies the countable exceptional set used in the proof of Theorem 4.3
of arXiv:1510.00860v1. -/
theorem exceptionalExtremeTiltDirections_countable
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    (exceptionalExtremeTiltDirections μ g hShape).Countable := by
  classical
  let tilt := oneSidedSupportTilt μ g hShape
  let gap : InteriorDirection → Set ℝ := fun ξ =>
    Ioo (tilt ξ false).val.1 (tilt ξ true).val.1
  have hdisjoint :
      (exceptionalExtremeTiltDirections μ g hShape).PairwiseDisjoint gap := by
    intro ξ hξ ζ hζ hne
    apply Set.disjoint_left.mpr
    intro z hzξ hzζ
    rcases hzξ with ⟨hzξ_left, hzξ_right⟩
    rcases hzζ with ⟨hzζ_left, hzζ_right⟩
    have hfirst_ne : ξ.val.1 ≠ ζ.val.1 := by
      intro hfirst
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · exact hfirst
      · apply NNReal.coe_injective
        have hξsum := ξ.property.2.2
        have hζsum := ζ.property.2.2
        have hfirstR : (ξ.val.1 : ℝ) = (ζ.val.1 : ℝ) := by
          exact_mod_cast hfirst
        change (ξ.val.2 : ℝ) = (ζ.val.2 : ℝ)
        linarith only [hξsum, hζsum, hfirstR]
    have hdirection :
        (ξ.val.1 : ℝ) < (ζ.val.1 : ℝ) ∨
        (ζ.val.1 : ℝ) < (ξ.val.1 : ℝ) := by
      exact lt_or_gt_of_ne (by exact_mod_cast hfirst_ne)
    -- Strict cross-direction support order separates the two open gaps.
    rcases hdirection with hξζ | hζξ
    · have hξExtreme :=
        oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
      have hζExtreme :=
        oneSidedSupportTilt_supports_and_extreme μ g hShape ζ
      have hcross : (tilt ξ true).val.1 ≤ (tilt ζ false).val.1 :=
        support_first_coord_le_of_direction_lt g hShape.2.1 ξ ζ
          (tilt ξ true) (tilt ζ false) hξζ hξExtreme.2.1 hζExtreme.1
      change (tilt ξ false).val.1 < (tilt ξ true).val.1 at hξ
      change (tilt ζ false).val.1 < (tilt ζ true).val.1 at hζ
      linarith only [hzξ_right, hzζ_left, hcross]
    · have hζExtreme :=
        oneSidedSupportTilt_supports_and_extreme μ g hShape ζ
      have hξExtreme :=
        oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
      have hcross : (tilt ζ true).val.1 ≤ (tilt ξ false).val.1 :=
        support_first_coord_le_of_direction_lt g hShape.2.1 ζ ξ
          (tilt ζ true) (tilt ξ false) hζξ hζExtreme.2.1 hξExtreme.1
      change (tilt ζ false).val.1 < (tilt ζ true).val.1 at hζ
      change (tilt ξ false).val.1 < (tilt ξ true).val.1 at hξ
      linarith only [hzζ_right, hzξ_left, hcross]
  -- Every exceptional direction has a nonempty open interval of first coordinates.
  have hcount : (exceptionalExtremeTiltDirections μ g hShape).Countable :=
    hdisjoint.countable_of_isOpen
      (fun ξ _ => by dsimp only [gap]; exact isOpen_Ioo)
      (fun ξ hξ => by
        change (tilt ξ false).val.1 < (tilt ξ true).val.1 at hξ
        exact nonempty_Ioo.mpr hξ)
  exact hcount

/-- Outside the exceptional directions the two one-sided support tilts agree.
This is the differentiability criterion in Section 2.1 of arXiv:1908.09040v3,
used in the proof of Theorem 4.3 of arXiv:1510.00860v1. -/
theorem oneSidedSupportTilts_eq_of_not_exceptional
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : InteriorDirection)
    (hξ : ξ ∉ exceptionalExtremeTiltDirections μ g hShape) :
    oneSidedSupportTilt μ g hShape ξ false =
      oneSidedSupportTilt μ g hShape ξ true := by
  have hExtreme := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
  have hfirst_le :
      (oneSidedSupportTilt μ g hShape ξ false).val.1 ≤
        (oneSidedSupportTilt μ g hShape ξ true).val.1 :=
    (hExtreme.2.2 (oneSidedSupportTilt μ g hShape ξ false) hExtreme.1).2
  have hnot : ¬ ((oneSidedSupportTilt μ g hShape ξ false).val.1 <
      (oneSidedSupportTilt μ g hShape ξ true).val.1) := by
    simpa only [exceptionalExtremeTiltDirections, Set.mem_ofPred_eq] using hξ
  have hfirst_eq :
      (oneSidedSupportTilt μ g hShape ξ false).val.1 =
        (oneSidedSupportTilt μ g hShape ξ true).val.1 :=
    le_antisymm hfirst_le (le_of_not_gt hnot)
  exact (supportTilt_coordinate_order g hShape.2.1
    (oneSidedSupportTilt μ g hShape ξ false)
    (oneSidedSupportTilt μ g hShape ξ true)).2 hfirst_eq

end LPP.GeodesicGeometry
