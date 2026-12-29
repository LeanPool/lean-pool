/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.FixedDirectionCocycles
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportFaceCompactness
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportFaceIntervals
public import LeanPool.LPPCommonDirection.Busemann.Process.RecoveringCocycleEdgeMeans
public import LeanPool.LPPCommonDirection.Martin2004.Probability.ShapeAboveMean
public import LeanPool.LPPCommonDirection.Martin2004.Probability.WeakNegativeShape
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.PositiveMomentTail
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Basic

/-!
# Endpoints of one-sided support faces

Strict edge means give strict gaps between supporting slopes and the axis means of the shape.
Each one-sided face and their union is an interval with attained interior endpoints, as
described in Section 2.1 of arXiv:1908.09040v3 and used in Theorem A.4.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.GeodesicGeometry



/-- Strict edge means and the shape's axis means force strict axis gaps for each
one-sided tilt. This helper supplies interior endpoints for the support-face
geometry of Section 2.1 of arXiv:1908.09040v3. -/
theorem oneSidedSupportTilt_axis_gaps
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 1)
    (hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    let tilt := oneSidedSupportTilt μ g hShape
    ∀ (ξ : InteriorDirection) (sign : Bool),
      g (1, 0) < -(tilt ξ sign).val.1 ∧
      g (0, 1) < -(tilt ξ sign).val.2 := by
  intro tilt ξ sign
  -- The moment assumptions give a finite mean and identify the shape on both axes.
  have hPositiveMomentForHelpers := hpos
  have hPositiveMomentForTail := hpos
  obtain ⟨q, hq, hqMoment⟩ := hPositiveMomentForTail
  have hTail : HasSqrtUpperTail μ :=
    positive_integrated_sqrt_tail_lt_top_of_moment μ hq hqMoment
  have hFiniteMean : HasFiniteMean μ :=
    integrable_id_of_negative_moment_and_positive_tail μ hneg hTail
  have hAxes := shape_axes_eq_weight_mean μ hFiniteMean g hShape
  -- Full-event data supplies the stationary recovering cocycle for this field.
  have hFixed := fixed_direction_cocycle_data
    μ hμ hneg hPositiveMomentForHelpers g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits ξ sign
  have hMeasurePreserving := measurePreserving_processShift_of_stationary
    μ hμ hneg hPositiveMomentForHelpers g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  have hEdgeMean := recovering_cocycle_edge_mean_gt_weight_mean
    μ hμ P processShift processEnvironment measurable_fst hWeightLaw
    hMeasurePreserving (fun x y => B ξ sign x y) hFixed.2.1
    (fun x i => hIntegrable ξ sign x (x + finiteEdgeStep i)) hFixed.2.2.1
  -- The prescribed edge means turn the strict mean inequalities into both gaps.
  have hEast : g (1, 0) < -(tilt ξ sign).val.1 := by
    have h := hEdgeMean 0
    have hPrescribed :
        (∫ s, B ξ sign 0 (finiteEdgeStep 0) s ∂P) =
          -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val 0 := by
      simpa only [zero_add] using hMean ξ sign 0 0
    rw [hPrescribed] at h
    rw [hAxes.1]
    exact h
  have hNorth : g (0, 1) < -(tilt ξ sign).val.2 := by
    have h := hEdgeMean 1
    have hPrescribed :
        (∫ s, B ξ sign 0 (finiteEdgeStep 1) s ∂P) =
          -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val 1 := by
      simpa only [zero_add] using hMean ξ sign 0 1
    rw [hPrescribed] at h
    rw [hAxes.2]
    exact h
  exact ⟨hEast, hNorth⟩

/-- Each one-sided support face has attained minimum and maximum directions and is
exactly the interval between them, as in Section 2.1 of arXiv:1908.09040v3.
This supplies the face geometry used in Theorem A.4(a). -/
theorem exists_supportFace_endpoints
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 1)
    (hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    let tilt := oneSidedSupportTilt μ g hShape
    ∃ left right : InteriorDirection → Bool → InteriorDirection,
      ∀ (ξ : InteriorDirection) (sign : Bool),
        left ξ sign ∈ supportFace g (tilt ξ sign) ∧
        right ξ sign ∈ supportFace g (tilt ξ sign) ∧
        (∀ η ∈ supportFace g (tilt ξ sign),
          ((left ξ sign).val.1 : ℝ) ≤ (η.val.1 : ℝ)) ∧
        (∀ η ∈ supportFace g (tilt ξ sign),
          (η.val.1 : ℝ) ≤ ((right ξ sign).val.1 : ℝ)) ∧
        (∀ η : InteriorDirection,
          η ∈ supportFace g (tilt ξ sign) ↔
            (left ξ sign).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ sign).val.1) := by
  classical
  intro tilt
  have hGaps := oneSidedSupportTilt_axis_gaps
    μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  have hAll : ∀ ξ sign, ∃ left right : InteriorDirection,
      left ∈ supportFace g (tilt ξ sign) ∧ right ∈ supportFace g (tilt ξ sign) ∧
      (∀ η ∈ supportFace g (tilt ξ sign),
        ((left.val.1 : ℝ) ≤ (η.val.1 : ℝ))) ∧
      (∀ η ∈ supportFace g (tilt ξ sign),
        (η.val.1 : ℝ) ≤ ((right.val.1 : ℝ))) ∧
      (∀ η : InteriorDirection, η ∈ supportFace g (tilt ξ sign) ↔
        left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1) := by
    intro ξ sign
    have hGap := hGaps ξ sign
    have hSupports := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
    let h := tilt ξ sign
    have hAt : SupportsAt g ξ h.val := by
      cases sign
      · exact hSupports.1
      · exact hSupports.2.1
    -- Compactness attains both extrema of this actual face.
    have hExtrema := supportFacesUnion_compact_nonempty_extrema_of_strict_axis_gaps
      g hShape.1 hShape.2.1 h h hGap.1 hGap.2 hGap.1 hGap.2
    obtain ⟨left, hleft, _⟩ := hExtrema.2.2.1
    obtain ⟨right, hright, _⟩ := hExtrema.2.2.2
    have hleftFace : left ∈ supportFace g h := by
      simpa [supportFacesUnion] using hleft.1
    have hrightFace : right ∈ supportFace g h := by
      simpa [supportFacesUnion] using hright.1
    have hleftMin : ∀ η ∈ supportFace g h, (left.val.1 : ℝ) ≤ (η.val.1 : ℝ) := by
      intro η hη
      exact hleft.2 η (by simpa [supportFacesUnion] using hη)
    have hrightMax : ∀ η ∈ supportFace g h, (η.val.1 : ℝ) ≤ (right.val.1 : ℝ) := by
      intro η hη
      exact hright.2 η (by simpa [supportFacesUnion] using hη)
    -- The equal-face union interval lemma gives the membership equivalence.
    have hInterval := supportFacesUnion_mem_iff_between_extrema
      g hShape.2.2.1 hShape.2.1 h h ξ left right hAt hAt
      (by simpa [supportFacesUnion] using hleftFace)
      (by simpa [supportFacesUnion] using hrightFace)
      hleft.2 hright.2
    have hCharacterization : ∀ η : InteriorDirection,
        η ∈ supportFace g h ↔
          (left.val.1 : ℝ) ≤ (η.val.1 : ℝ) ∧ (η.val.1 : ℝ) ≤ (right.val.1 : ℝ) := by
      intro η
      simpa [supportFacesUnion] using hInterval η
    have hCharacterizationNN : ∀ η : InteriorDirection,
        η ∈ supportFace g h ↔ left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1 := by
      intro η
      constructor
      · intro hη
        have hη' := (hCharacterization η).mp hη
        exact ⟨by exact_mod_cast hη'.1, by exact_mod_cast hη'.2⟩
      · rintro ⟨hleftη, hηright⟩
        apply (hCharacterization η).mpr
        exact ⟨by exact_mod_cast hleftη, by exact_mod_cast hηright⟩
    exact ⟨left, right, hleftFace, hrightFace, hleftMin, hrightMax,
      fun η => hCharacterizationNN η⟩
  choose left hLeft using hAll
  choose right hEndpoints using hLeft
  exact ⟨left, right, hEndpoints⟩

/-- The union of the support faces has attained extrema and is exactly the interval
between them, as in Section 2.1 of arXiv:1908.09040v3. This supplies the
face geometry used in Theorem A.4(e). -/
theorem exists_supportFacesUnion_endpoints
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 1)
    (hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
    (hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    let tilt := oneSidedSupportTilt μ g hShape
    let U := fun ξ : InteriorDirection => supportFacesUnion g (tilt ξ false) (tilt ξ true)
    ∃ left right : InteriorDirection → InteriorDirection,
      ∀ ξ : InteriorDirection,
        left ξ ∈ U ξ ∧
        right ξ ∈ U ξ ∧
        (∀ η ∈ U ξ, ((left ξ).val.1 : ℝ) ≤ (η.val.1 : ℝ)) ∧
        (∀ η ∈ U ξ, (η.val.1 : ℝ) ≤ ((right ξ).val.1 : ℝ)) ∧
        (∀ η : InteriorDirection,
          η ∈ U ξ ↔ (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1) := by
  classical
  intro tilt U
  have hGaps := oneSidedSupportTilt_axis_gaps
    μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  have hAll : ∀ ξ, ∃ left right : InteriorDirection,
      left ∈ supportFacesUnion g (tilt ξ false) (tilt ξ true) ∧
      right ∈ supportFacesUnion g (tilt ξ false) (tilt ξ true) ∧
      (∀ η ∈ supportFacesUnion g (tilt ξ false) (tilt ξ true),
        ((left.val.1 : ℝ) ≤ (η.val.1 : ℝ))) ∧
      (∀ η ∈ supportFacesUnion g (tilt ξ false) (tilt ξ true),
        (η.val.1 : ℝ) ≤ ((right.val.1 : ℝ))) ∧
      (∀ η : InteriorDirection,
        η ∈ supportFacesUnion g (tilt ξ false) (tilt ξ true) ↔
          left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1) := by
    intro ξ
    have hGapMinus := hGaps ξ false
    have hGapPlus := hGaps ξ true
    have hSupports := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
    let hMinus := tilt ξ false
    let hPlus := tilt ξ true
    -- The strict gaps make the actual union compact with attained extrema.
    have hExtrema := supportFacesUnion_compact_nonempty_extrema_of_strict_axis_gaps
      g hShape.1 hShape.2.1 hMinus hPlus
      hGapMinus.1 hGapMinus.2 hGapPlus.1 hGapPlus.2
    obtain ⟨left, hleft, _⟩ := hExtrema.2.2.1
    obtain ⟨right, hright, _⟩ := hExtrema.2.2.2
    have hAtMinus : SupportsAt g ξ hMinus.val := hSupports.1
    have hAtPlus : SupportsAt g ξ hPlus.val := hSupports.2.1
    -- The two-face interval lemma fills every direction between these extrema.
    have hInterval := supportFacesUnion_mem_iff_between_extrema
      g hShape.2.2.1 hShape.2.1 hMinus hPlus ξ left right
      hAtMinus hAtPlus hleft.1 hright.1 hleft.2 hright.2
    have hCharacterization : ∀ η : InteriorDirection,
        η ∈ supportFacesUnion g hMinus hPlus ↔
          (left.val.1 : ℝ) ≤ (η.val.1 : ℝ) ∧ (η.val.1 : ℝ) ≤ (right.val.1 : ℝ) :=
      hInterval
    have hCharacterizationNN : ∀ η : InteriorDirection,
        η ∈ supportFacesUnion g hMinus hPlus ↔ left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1 := by
      intro η
      constructor
      · intro hη
        have hη' := (hCharacterization η).mp hη
        exact ⟨by exact_mod_cast hη'.1, by exact_mod_cast hη'.2⟩
      · rintro ⟨hleftη, hηright⟩
        apply (hCharacterization η).mpr
        exact ⟨by exact_mod_cast hleftη, by exact_mod_cast hηright⟩
    have hleftU : left ∈ U ξ := by
      simpa [U, supportFacesUnion, hMinus, hPlus] using hleft.1
    have hrightU : right ∈ U ξ := by
      simpa [U, supportFacesUnion, hMinus, hPlus] using hright.1
    have hleftMin : ∀ η ∈ U ξ, (left.val.1 : ℝ) ≤ (η.val.1 : ℝ) := by
      intro η hη
      have hη' : η ∈ supportFacesUnion g hMinus hPlus := by
        simpa [U, hMinus, hPlus] using hη
      exact hleft.2 η hη'
    have hrightMax : ∀ η ∈ U ξ, (η.val.1 : ℝ) ≤ (right.val.1 : ℝ) := by
      intro η hη
      have hη' : η ∈ supportFacesUnion g hMinus hPlus := by
        simpa [U, hMinus, hPlus] using hη
      exact hright.2 η hη'
    have hCharacterizationU : ∀ η : InteriorDirection,
        η ∈ U ξ ↔ left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1 := by
      intro η
      simpa [U, hMinus, hPlus] using hCharacterizationNN η
    exact ⟨left, right, hleftU, hrightU, hleftMin, hrightMax, hCharacterizationU⟩
  choose left hLeft using hAll
  choose right hEndpoints using hLeft
  exact ⟨left, right, hEndpoints⟩

end LPP.GeodesicGeometry
