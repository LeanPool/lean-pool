/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFacesUnion
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltCoordinate
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessSample
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.OrderedFieldEquality

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-!
# Equality of fields at differentiable directions

At a differentiable direction, the two signed cocycles have equal edge means and hence agree
almost surely. Contact-point differentiability also identifies the corresponding same-sign
fields, using Section 2.1 and Theorem A.1(d) and (k) of arXiv:1908.09040v3.
These identifications support Theorem A.4(e).
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann

namespace LPP.GeodesicGeometry

/-- At a differentiable direction, the two signed cocycles agree almost surely
on every pair. The proof uses the ordered-field equality theorem after the
common support tilt gives equal edge means.
Source: Theorem A.1(k) of arXiv:1908.09040v3. This supports Theorem A.4(e). -/
theorem ae_eq_of_differentiable_signed_fields
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample) (ξ : InteriorDirection)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (hIntegrable : ∀ (sign : Bool) (x y : Lattice),
      Integrable (B ξ sign x y) P)
    (hMean : ∀ (sign : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ sign x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val i)
    (hCocycle : ∀ s ∈ C, ∀ (sign : Bool) (x y z : Lattice),
      B ξ sign x y s + B ξ sign y z s = B ξ sign x z s)
    (hSignOrder : ∀ s ∈ C, ∀ x : Lattice,
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (hDiff : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val)) :
    ∀ᵐ s ∂P, ∀ x y : Lattice,
      B ξ true x y s = B ξ false x y s := by
  have hCae : ∀ᵐ s ∂P, s ∈ C :=
    (mem_ae_iff_prob_eq_one hCMeasurable).mpr hCFull
  -- Full-event additivity supplies both hypotheses of the ordered-field lemma.
  have hAddTrue : ∀ᵐ s ∂P, isAdditive (fun x y => B ξ true x y s) := by
    filter_upwards [hCae] with s hs
    intro x y z
    exact hCocycle s hs true x y z
  have hAddFalse : ∀ᵐ s ∂P, isAdditive (fun x y => B ξ false x y s) := by
    filter_upwards [hCae] with s hs
    intro x y z
    exact hCocycle s hs false x y z
  -- Differentiability identifies the two prescribed support tilts.
  have hTilt := oneSidedSupportTilt_eq_of_differentiable μ g hShape ξ hDiff
  have hMeans : ∀ (x : Lattice) (i : Fin 2),
      (∫ s, B ξ true x (x + finiteEdgeStep i) s ∂P) =
        ∫ s, B ξ false x (x + finiteEdgeStep i) s ∂P := by
    intro x i
    rw [hMean true x i, hMean false x i, hTilt]
  -- Opposite orders and equal means force edge equality, then additivity extends it.
  apply ae_eq_of_opposite_edge_orders_same_means P
    (fun x y s => B ξ true x y s) (fun x y s => B ξ false x y s)
    hAddTrue hAddFalse
    (fun x i => hIntegrable true x (x + finiteEdgeStep i))
    (fun x i => hIntegrable false x (x + finiteEdgeStep i))
    ?_ hMeans
  filter_upwards [hCae] with s hs
  intro x
  exact hSignOrder s hs x

/-- At differentiable directions, each signed field agrees with its own
endpoint field whenever that endpoint belongs to the two-face union. In
particular this applies to the left and right endpoints in Theorem A.4(e).
Source: Section 2.1 and Theorem A.1(d) of arXiv:1908.09040v3.
This identification supports Theorem A.4(e). -/
theorem same_sign_fields_eq_at_differentiable_face_endpoints
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (hEqualGradients : ∀ (ξ ζ : InteriorDirection) (sign : Bool),
      oneSidedSupportTilt μ g hShape ξ sign =
        oneSidedSupportTilt μ g hShape ζ sign →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ sign x y s = B ζ sign x y s)
    (ξ left right : InteriorDirection)
    (hDiffξ : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val))
    (hDiffLeft : DifferentiableAt ℝ (quadrantExtension g)
      (quadrantInclusion left.val))
    (hDiffRight : DifferentiableAt ℝ (quadrantExtension g)
      (quadrantInclusion right.val))
    (hLeft : left ∈ supportFacesUnion g
      (oneSidedSupportTilt μ g hShape ξ false)
      (oneSidedSupportTilt μ g hShape ξ true))
    (hRight : right ∈ supportFacesUnion g
      (oneSidedSupportTilt μ g hShape ξ false)
      (oneSidedSupportTilt μ g hShape ξ true)) :
    (∀ (sign : Bool) (x y : Lattice) (s : ProcessSample),
      B ξ sign x y s = B left sign x y s) ∧
    (∀ (sign : Bool) (x y : Lattice) (s : ProcessSample),
      B ξ sign x y s = B right sign x y s) := by
  have hTiltAtξ := oneSidedSupportTilt_eq_of_differentiable μ g hShape ξ hDiffξ
  -- Reduce each endpoint's face-union membership to one of its contact faces.
  have hLeftContact :
      left ∈ supportFace g (oneSidedSupportTilt μ g hShape ξ false) ∨
      left ∈ supportFace g (oneSidedSupportTilt μ g hShape ξ true) := hLeft
  have hRightContact :
      right ∈ supportFace g (oneSidedSupportTilt μ g hShape ξ false) ∨
      right ∈ supportFace g (oneSidedSupportTilt μ g hShape ξ true) := hRight
  constructor
  · intro sign x y s
    -- Endpoint differentiability identifies each contact tilt with its requested sign tilt.
    rcases hLeftContact with hContact | hContact
    · have hEndpointTilt := oneSidedSupportTilt_eq_at_differentiable_face_point
        μ g hShape ξ left false sign hDiffLeft hContact
      have hSameTilt : oneSidedSupportTilt μ g hShape ξ sign =
          oneSidedSupportTilt μ g hShape left sign := by
        calc
          oneSidedSupportTilt μ g hShape ξ sign =
              oneSidedSupportTilt μ g hShape ξ false := by
                cases sign <;> simp [hTiltAtξ]
          _ = oneSidedSupportTilt μ g hShape left sign := hEndpointTilt
      exact hEqualGradients ξ left sign hSameTilt x y s
    · have hEndpointTilt := oneSidedSupportTilt_eq_at_differentiable_face_point
        μ g hShape ξ left true sign hDiffLeft hContact
      have hSameTilt : oneSidedSupportTilt μ g hShape ξ sign =
          oneSidedSupportTilt μ g hShape left sign := by
        calc
          oneSidedSupportTilt μ g hShape ξ sign =
              oneSidedSupportTilt μ g hShape ξ true := by
                cases sign <;> simp [hTiltAtξ]
          _ = oneSidedSupportTilt μ g hShape left sign := hEndpointTilt
      exact hEqualGradients ξ left sign hSameTilt x y s
  · intro sign x y s
    -- Endpoint differentiability identifies each contact tilt with its requested sign tilt.
    rcases hRightContact with hContact | hContact
    · have hEndpointTilt := oneSidedSupportTilt_eq_at_differentiable_face_point
        μ g hShape ξ right false sign hDiffRight hContact
      have hSameTilt : oneSidedSupportTilt μ g hShape ξ sign =
          oneSidedSupportTilt μ g hShape right sign := by
        calc
          oneSidedSupportTilt μ g hShape ξ sign =
              oneSidedSupportTilt μ g hShape ξ false := by
                cases sign <;> simp [hTiltAtξ]
          _ = oneSidedSupportTilt μ g hShape right sign := hEndpointTilt
      exact hEqualGradients ξ right sign hSameTilt x y s
    · have hEndpointTilt := oneSidedSupportTilt_eq_at_differentiable_face_point
        μ g hShape ξ right true sign hDiffRight hContact
      have hSameTilt : oneSidedSupportTilt μ g hShape ξ sign =
          oneSidedSupportTilt μ g hShape right sign := by
        calc
          oneSidedSupportTilt μ g hShape ξ sign =
              oneSidedSupportTilt μ g hShape ξ true := by
                cases sign <;> simp [hTiltAtξ]
          _ = oneSidedSupportTilt μ g hShape right sign := hEndpointTilt
      exact hEqualGradients ξ right sign hSameTilt x y s

end LPP.GeodesicGeometry
