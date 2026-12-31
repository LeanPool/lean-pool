/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.HomogeneousRescaling
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportIdentities
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationWeights
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Calibration and gradient faces

A calibrated up-right ray is a semi-infinite geodesic. A supporting plane touches the shape
exactly on its gradient face. The antidiagonal level increases by one along each ray. This
supports Lemma 3.2 and the cocycle definitions in Section 2.2 of *Geodesics with a common
direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private theorem shapeGradient_self_eq_value
    (g : DifferentiableShape)
    (hHom : IsHomogeneous g.val) (ξ : Direction) :
    shapeGradient g ξ (quadrantInclusion ξ.val) = g.val ξ.val := by
  -- Differentiability supplies the ambient derivative at this interior point.
  have hAt : DifferentiableAt ℝ (quadrantExtension g.val)
      (quadrantInclusion ξ.val) :=
    g.property _ (by exact_mod_cast ξ.property.1) (by exact_mod_cast ξ.property.2.1)
  let D := fderiv ℝ (quadrantExtension g.val) (quadrantInclusion ξ.val)
  have hF : HasFDerivAt (quadrantExtension g.val) D
      (quadrantInclusion ξ.val) := by
    simpa only [D] using hAt.hasFDerivAt
  -- Positive homogeneity identifies the radial derivative with the value.
  have hScale (r : ℝ) (hr : 0 ≤ r) (z : ℝ × ℝ) :
      quadrantExtension g.val (r • z) = r * quadrantExtension g.val z :=
    quadrantExtension_smul g.val hHom ⟨r, hr⟩ z
  have hEuler : D (quadrantInclusion ξ.val) =
      quadrantExtension g.val (quadrantInclusion ξ.val) := by
    have h := HasFDerivAt.apply_self_eq_smul_of_eventuallyEq hF
      (hasDerivAt_id (1 : ℝ)) (by
      filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
      exact hScale r hr.le (quadrantInclusion ξ.val))
    simpa only [one_smul] using h
  simpa only [shapeGradient, D, quadrantExtension_quadrantInclusion] using hEuler

/-- Contact with a linear majorant identifies the gradient: the supporting-plane gap has a local
minimum at the interior contact point (Lemma 3.2(b)). -/
theorem shapeGradient_eq_of_majorant_contact
    (g : DifferentiableShape) (D : (ℝ × ℝ) →L[ℝ] ℝ)
    (hMajorant : ∀ z : Quadrant, g.val z ≤ D (quadrantInclusion z))
    (ζ : Direction) (hContact : g.val ζ.val = D (quadrantInclusion ζ.val)) :
    shapeGradient g ζ = D := by
  -- Near an interior contact point the supporting-plane gap is nonnegative.
  have hMin : IsLocalMin (fun z => D z - quadrantExtension g.val z)
      (quadrantInclusion ζ.val) := by
    have hPos₁ : 0 < (quadrantInclusion ζ.val).1 := by exact_mod_cast ζ.property.1
    have hPos₂ : 0 < (quadrantInclusion ζ.val).2 := by exact_mod_cast ζ.property.2.1
    filter_upwards [closedQuadrant_mem_nhds (quadrantInclusion ζ.val) hPos₁ hPos₂]
      with z hz
    rw [quadrantExtension_quadrantInclusion, hContact, sub_self]
    have hBound := hMajorant (toQuadrant z)
    rw [quadrantInclusion_toQuadrant z hz.1 hz.2] at hBound
    exact sub_nonneg.mpr hBound
  -- Differentiate the gap at its minimum; its differential is D minus ∇g.
  have hDiff : DifferentiableAt ℝ (quadrantExtension g.val)
      (quadrantInclusion ζ.val) :=
    g.property _ (by exact_mod_cast ζ.property.1) (by exact_mod_cast ζ.property.2.1)
  have hZero : D - shapeGradient g ζ = 0 :=
    hMin.hasFDerivAt_eq_zero (D.hasFDerivAt.sub hDiff.hasFDerivAt)
  exact (sub_eq_zero.mp hZero).symm

/-- The antidiagonal level of a ray increases by one at each step (Section 2.1). -/
theorem Proof.semiInfiniteGeodesic_level (ω : WeightEnvironment) (u : Lattice)
    (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u]) (n : ℕ) :
    antidiagonalLevel (π n) = antidiagonalLevel u + (n : ℤ) := by
  -- Ordinary geodesicity supplies an up-right ray rooted at the given vertex.
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  rcases hπ with ⟨hStart, hRay, _⟩
  have hLevel := hRay.level n
  rw [hStart] at hLevel
  simpa only [antidiagonalLevel] using hLevel

/-- A ray calibrated by a recovering cocycle is an ordinary geodesic (Section 2.2, equation
`eq:calibration`). -/
theorem Proof.isSemiInfiniteGeodesic_of_isBusemannGeodesic
    (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    (u : Lattice) (π : ℕ → Lattice) (hπ : IsBusemannGeodesic ω B u π) :
    π ∈ 𝒢[ω,u] := by
  -- Represent each segment of the ray by its finite trace.
  rcases hπ with ⟨hStart, hRay, hCal⟩
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π
  refine ⟨hStart, hRay, ?_⟩
  intro m N _hN
  obtain ⟨d, p, hLength, hTrace⟩ :=
    LPP.GeodesicGeometry.exists_upRightRay_segment_path π hRay m N
  have hCalPath (i : Fin (d.1 + d.2)) :
      B.val (p.vertex i.castSucc) (p.vertex i.succ) = ω (p.vertex i.castSucc) := by
    rw [hTrace i.castSucc, hTrace i.succ]
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using hCal (m + i.val)
  -- The calibrated path attains the cocycle bound on all competing path weights.
  have hWeight := (pathWeight_le_and_eq_iff_calibrated ω B (π m) d p).2.mpr hCalPath
  have hPassage := (lastPassage_le_and_eq_iff_calibrated ω B (π m) d).1
  refine ⟨d, p, hLength, hTrace, le_antisymm (pathWeight_le_lastPassage ω p) ?_⟩
  rw [hWeight]
  exact hPassage

/-- The gradient face is the contact face of its supporting plane (Lemma 3.2(b)). -/
theorem Proof.gFace_eq_supportFace (μ : Measure ℝ)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) (ξ : Direction)
    (h : SupportTilt g.val) (hh : SupportsAt g.val ξ h.val) :
    𝒰[g, ξ] = supportFace g.val h := by
  have hHom := hShape.2.1
  -- Support at ξ gives a global linear majorant and contact at ξ.
  have hMajorantContact :=
    (supportsAt_iff_through_origin_majorant_and_contact g.val ξ h.val hHom).mp hh
  let D : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-h.val.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-h.val.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hMajorant (z : Quadrant) : g.val z ≤ D (quadrantInclusion z) :=
    hMajorantContact.1 z
  have hAtξ : shapeGradient g ξ = D :=
    shapeGradient_eq_of_majorant_contact g D hMajorant ξ hMajorantContact.2
  ext ζ
  change shapeGradient g ζ = shapeGradient g ξ ↔ SupportsAt g.val ζ h.val
  constructor
  · intro hGradient
    -- Equal gradients and homogeneity give contact at ζ with the same plane.
    have hContactζ : g.val ζ.val =
        (-h.val.1) * (ζ.val.1 : ℝ) + (-h.val.2) * (ζ.val.2 : ℝ) := by
      calc
        g.val ζ.val = shapeGradient g ζ (quadrantInclusion ζ.val) :=
          (shapeGradient_self_eq_value g hHom ζ).symm
        _ = shapeGradient g ξ (quadrantInclusion ζ.val) := by rw [hGradient]
        _ = D (quadrantInclusion ζ.val) := by rw [hAtξ]
        _ = (-h.val.1) * (ζ.val.1 : ℝ) + (-h.val.2) * (ζ.val.2 : ℝ) := by
              rfl
    exact (supportsAt_iff_through_origin_majorant_and_contact g.val ζ h.val hHom).mpr
      ⟨hMajorantContact.1, hContactζ⟩
  · intro hSupport
    -- Contact at both differentiability points makes their gradients equal.
    have hContactζ :=
      ((supportsAt_iff_through_origin_majorant_and_contact g.val ζ h.val hHom).mp
        hSupport).2
    exact (shapeGradient_eq_of_majorant_contact g D hMajorant ζ hContactζ).trans hAtξ.symm

end LPP.NoThreeGeodesics
