/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeGradientAxisLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Supporting planes and gradient faces

The gradient plane bounds the shape on the closed direction segment. Interior contact identifies
the gradient, and divergent transverse derivatives exclude contact at either axis. This supports
Lemma 3.2(b) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.NoThreeGeodesics

private theorem approachDirection_axis_neBot (north : Bool) :
    NeBot (approachDirection (if north then (0, 1) else (1, 0))) := by
  -- A sequence of actual interior directions witnesses approach to either axis.
  let t (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  let ξ (n : ℕ) : Direction := ⟨(1 / (1 + t n), t n / (1 + t n)), by
    have ht : 0 < t n := by dsimp [t]; positivity
    refine ⟨by positivity, by positivity, ?_⟩
    have hsum : (1 / (1 + t n) : ℝ≥0) + t n / (1 + t n) = 1 := by
      rw [← add_div, div_self (by positivity)]
    exact_mod_cast hsum⟩
  have ht : Tendsto t atTop (𝓝 (0 : ℝ≥0)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hden : Tendsto (fun n => 1 + t n) atTop (𝓝 (1 : ℝ≥0)) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  have hfirst : Tendsto (fun n => 1 / (1 + t n)) atTop (𝓝 (1 : ℝ≥0)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ≥0))).div hden one_ne_zero
    simp only [div_one] at h
    exact h
  have hsecond : Tendsto (fun n => t n / (1 + t n)) atTop (𝓝 (0 : ℝ≥0)) := by
    have h := ht.div hden one_ne_zero
    simp only [zero_div] at h
    exact h
  have hEast : Tendsto (fun n => (ξ n).val) atTop (𝓝 ((1, 0) : Quadrant)) :=
    hfirst.prodMk_nhds hsecond
  cases north
  · exact (tendsto_comap_iff.mpr hEast : Tendsto ξ atTop (approachDirection (1, 0))).neBot
  · let η (n : ℕ) : Direction := ⟨(ξ n).val.swap, (ξ n).property.2.1, (ξ n).property.1, by
      change ((ξ n).val.2 : ℝ) + ((ξ n).val.1 : ℝ) = 1
      exact (add_comm _ _).trans (ξ n).property.2.2⟩
    have hNorth : Tendsto (fun n => (η n).val) atTop (𝓝 ((0, 1) : Quadrant)) := by
      exact hsecond.prodMk_nhds hfirst
    exact (tendsto_comap_iff.mpr hNorth : Tendsto η atTop (approachDirection (0, 1))).neBot

private theorem shapeGradient_axis_contact_impossible
    (g : DifferentiableShape) (hHom : IsHomogeneous g.val)
    (hConc : IsConcaveOnQuadrant g.val) (ξ : Direction) (north : Bool)
    (hLimit : Tendsto (fun ζ : Direction =>
        if north then shapeGradient g ζ (1, 0) else shapeGradient g ζ (0, 1))
      (approachDirection (if north then (0, 1) else (1, 0))) atTop) :
    g.val (if north then (0, 1) else (1, 0)) ≠
      shapeGradient g ξ (quadrantInclusion (if north then (0, 1) else (1, 0))) := by
  intro hContact
  let D := shapeGradient g ξ
  have hMajor := (shapeGradient_majorant_and_contact g hHom hConc ξ).1
  -- Axis contact bounds every transverse boundary secant by this plane's slope.
  have hBound (ζ : Direction) :
      (if north then shapeGradient g ζ (1, 0) else shapeGradient g ζ (0, 1)) ≤
        (if north then D (1, 0) else D (0, 1)) := by
    let x : ℝ := if north then (ζ.val.2 : ℝ) else (ζ.val.1 : ℝ)
    let y : ℝ := if north then (ζ.val.1 : ℝ) else (ζ.val.2 : ℝ)
    let longitudinal := if north then shapeGradient g ζ (0, 1) else shapeGradient g ζ (1, 0)
    let transverse := if north then shapeGradient g ζ (1, 0) else shapeGradient g ζ (0, 1)
    let axisValue := g.val (if north then (0, 1) else (1, 0))
    let planeSlope := if north then D (1, 0) else D (0, 1)
    let boundarySecant := (g.val ζ.val - x * axisValue) / y
    have hx : 0 ≤ x := by cases north <;> exact NNReal.coe_nonneg _
    have hy : 0 < y := by
      cases north
      · exact_mod_cast ζ.property.2.1
      · exact_mod_cast ζ.property.1
    have hTangent := shapeGradient_majorant_and_contact g hHom hConc ζ
    have hAxis : axisValue ≤ longitudinal := by
      have h := hTangent.1 (if north then (0, 1) else (1, 0))
      cases north <;> simpa [axisValue, longitudinal, quadrantInclusion] using h
    have hEuler : g.val ζ.val = x * longitudinal + y * transverse := by
      rw [hTangent.2, shapeGradient_apply_quadrantInclusion]
      cases north <;> simp [x, y, longitudinal, transverse, add_comm]
    have hPlane : g.val ζ.val ≤ x * axisValue + y * planeSlope := by
      have h := hMajor ζ.val
      rw [shapeGradient_apply_quadrantInclusion] at h
      cases north
      · change g.val (1, 0) = D (1, 0) at hContact
        change g.val ζ.val ≤ (ζ.val.1 : ℝ) * g.val (1, 0) + (ζ.val.2 : ℝ) * D (0, 1)
        rw [hContact]
        exact h
      · change g.val (0, 1) = D (0, 1) at hContact
        change g.val ζ.val ≤ (ζ.val.2 : ℝ) * g.val (0, 1) + (ζ.val.1 : ℝ) * D (1, 0)
        rw [hContact]
        exact (le_of_eq (add_comm _ _)).trans' h
    have hDerivativeLeSecant : transverse ≤ boundarySecant := by
      apply (le_div_iff₀ hy).mpr
      nlinarith only [hEuler, mul_le_mul_of_nonneg_left hAxis hx]
    have hSecantLePlane : boundarySecant ≤ planeSlope := by
      apply (div_le_iff₀ hy).mpr
      linarith only [hPlane]
    exact hDerivativeLeSecant.trans hSecantLePlane
  -- The divergent transverse derivatives contradict the uniform secant bound.
  have := approachDirection_axis_neBot north
  obtain ⟨ζ, hζ⟩ := (hLimit.eventually (eventually_gt_atTop
    (if north then D (1, 0) else D (0, 1)))).exists
  exact (not_lt_of_ge (hBound ζ)) hζ

/-- The gradient plane supports the closed direction segment and contacts it exactly on the
interior gradient face, under absolute moments (Lemma 3.2(b)). -/
theorem gFace_support_inequality_of_absolute_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∀ (ξ : Direction) (ζ : Quadrant), ζ ∈ closedUnitDirections →
      g.val ζ ≤ (shapeGradient g ξ) (quadrantInclusion ζ) ∧
        (g.val ζ = (shapeGradient g ξ) (quadrantInclusion ζ) ↔
          ζ ∈ Subtype.val '' 𝒰[g, ξ]) := by
  -- Prove the gradient limits before using them to exclude boundary contact.
  have hAxes := shape_gradient_axis_limits_of_absolute_moment μ hμ hmoment g hShape
  intro ξ
  have hTangent := shapeGradient_majorant_and_contact g hShape.2.1 hShape.2.2.1 ξ
  -- Interior contact differentiates a minimum; equal gradients give Euler contact.
  have hInterior (η : Direction) :
      g.val η.val = shapeGradient g ξ (quadrantInclusion η.val) ↔ η ∈ gFace g ξ := by
    constructor
    · intro hContact
      exact shapeGradient_eq_of_majorant_contact g (shapeGradient g ξ) hTangent.1 η hContact
    · intro hη
      have hEuler := (shapeGradient_majorant_and_contact g hShape.2.1 hShape.2.2.1 η).2
      exact hEuler.trans (congrArg (fun D => D (quadrantInclusion η.val)) hη)
  -- Transverse secants exclude both axes from contact.
  have hNoEast := shapeGradient_axis_contact_impossible g hShape.2.1 hShape.2.2.1
    ξ false hAxes.1
  have hNoNorth := shapeGradient_axis_contact_impossible g hShape.2.1 hShape.2.2.1
    ξ true hAxes.2.2.1
  intro ζ hζ
  refine ⟨hTangent.1 ζ, ?_⟩
  constructor
  · intro hContact
    have hPositive : 0 < ζ.1 ∧ 0 < ζ.2 := by
      constructor
      · by_contra h
        have hz : ζ.1 = 0 := le_antisymm (not_lt.mp h) bot_le
        have hy : ζ.2 = 1 := by
          apply NNReal.coe_injective
          change (ζ.1 : ℝ) + (ζ.2 : ℝ) = 1 at hζ
          simpa only [hz, NNReal.coe_zero, NNReal.coe_one, zero_add] using hζ
        exact hNoNorth ((congrArg g.val (Prod.ext hz hy)).symm.trans
          (hContact.trans (congrArg (fun q => shapeGradient g ξ (quadrantInclusion q))
            (Prod.ext hz hy))))
      · by_contra h
        have hz : ζ.2 = 0 := le_antisymm (not_lt.mp h) bot_le
        have hx : ζ.1 = 1 := by
          apply NNReal.coe_injective
          change (ζ.1 : ℝ) + (ζ.2 : ℝ) = 1 at hζ
          simpa only [hz, NNReal.coe_zero, NNReal.coe_one, add_zero] using hζ
        exact hNoEast ((congrArg g.val (Prod.ext hx hz)).symm.trans
          (hContact.trans (congrArg (fun q => shapeGradient g ξ (quadrantInclusion q))
            (Prod.ext hx hz))))
    let η : Direction := ⟨ζ, hPositive.1, hPositive.2, hζ⟩
    exact ⟨η, (hInterior η).mp hContact, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact (hInterior η).mpr hη

/-- The shape gradient supports the closed direction segment, with equality exactly on the
interior gradient face (Lemma 3.2(b)). -/
theorem Proof.gFace_support_inequality
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∀ (ξ : Direction) (ζ : Quadrant), ζ ∈ closedUnitDirections →
      g.val ζ ≤ (shapeGradient g ξ) (quadrantInclusion ζ) ∧
        (g.val ζ = (shapeGradient g ξ) (quadrantInclusion ζ) ↔
          ζ ∈ Subtype.val '' 𝒰[g, ξ]) := by
  exact gFace_support_inequality_of_absolute_moment μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) g hShape

end LPP.NoThreeGeodesics
