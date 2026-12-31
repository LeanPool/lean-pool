/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicGeometryAgreement
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.SelectedGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveringPathOrder
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.CoordinateSwapCocycles
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessReflection
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseSignedDirectedness
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes

/-!
# Gradient faces of calibrated geodesics

Both tie-rule paths of either Busemann branch are directed into its gradient face. Reflection
handles the minus branch, and path order confines every calibrated ray, proving Theorem 3.5(f)
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open Filter MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry
open scoped Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem is_face_directed_of_between_rays
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (u : Lattice) (π leftRay rightRay : ℕ → Lattice)
    (hπStart : π 0 = u) (hπRay : IsUpRightRay π)
    (hLeftStart : leftRay 0 = u) (hLeftRay : IsUpRightRay leftRay)
    (hLeftDirected : IsFaceDirected g ξ leftRay)
    (hRightStart : rightRay 0 = u) (hRightRay : IsUpRightRay rightRay)
    (hRightDirected : IsFaceDirected g ξ rightRay)
    (hBetween : ∀ n, (leftRay n).1 ≤ (π n).1 ∧ (π n).1 ≤ (rightRay n).1) :
    IsFaceDirected g ξ π := by
  -- Compact face endpoints turn the outer rays into scalar ratio bounds.
  obtain ⟨faceLeft, faceRight, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  change GeodesicGeometry.IsDirectedInto leftRay (Subtype.val '' gFace g ξ)
    at hLeftDirected
  change GeodesicGeometry.IsDirectedInto rightRay (Subtype.val '' gFace g ξ)
    at hRightDirected
  have hLeftRatio := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u leftRay hLeftStart hLeftRay (gFace g ξ) (faceLeft ξ) (faceRight ξ)
    (fun η hη => by
      have h := (hInterval ξ η).mp hη
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
    hLeftDirected
  have hRightRatio := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u rightRay hRightStart hRightRay (gFace g ξ) (faceLeft ξ) (faceRight ξ)
    (fun η hη => by
      have h := (hInterval ξ η).mp hη
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
    hRightDirected
  -- Pointwise path order carries these bounds to the calibrated ray.
  have hLeftOrder := GeodesicGeometry.horizontal_ratio_limits_mono u leftRay π
    hLeftStart hLeftRay hπStart hπRay (fun n => (hBetween n).1)
  have hRightOrder := GeodesicGeometry.horizontal_ratio_limits_mono u π rightRay
    hπStart hπRay hRightStart hRightRay (fun n => (hBetween n).2)
  have hRatioBounds :
      (faceLeft ξ).val.1 ≤
          liminf (fun n : ℕ => (((π n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)) atTop ∧
        limsup (fun n : ℕ => (((π n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)) atTop ≤
          (faceRight ξ).val.1 := by
    constructor
    · have h := hLeftRatio.1
      simpa only using h.trans hLeftOrder.1
    · have h := hRightRatio.2
      simpa only using hRightOrder.2.trans h
  exact GeodesicGeometry.isDirectedInto_of_horizontal_ratio_bounds
    u π hπStart hπRay (gFace g ξ) (faceLeft ξ) (faceRight ξ)
    (fun η => hInterval ξ η) hRatioBounds

private theorem exists_plus_selected_ray_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment, MeasurableSet E ∧ weightLaw μ E = 1 ∧ E ⊆ P.event ∧
      ∀ ω ∈ E, ∀ (ξ : Direction) (tieEast : Bool) (u : Lattice),
        IsFaceDirected g ξ (selectedCocycleGeodesic (P.plus ξ ω) tieEast u) := by
  classical
  -- Use the cited fixed-direction confinement for arbitrary calibrated plus rays.
  obtain ⟨Bm, Bp, hAgreement, hClass, hMean, hWithin, hCross, hLimits,
      _hRealization, _hUnique, hGeometry⟩ :=
    GeodesicGeometry.Canonical.exists_canonical_selected_geodesic_events
      μ hμ hmoment g.val hShape
  have hCanonicalEquality := P.canonical.2.2 Bm Bp
    ⟨hAgreement, hClass, hMean, hWithin, hCross, hLimits⟩
  let ι := GeodesicGeometry.directionalTiltIndex μ hμ hmoment g.val hShape
  rcases hGeometry with ⟨hIndex, E₀, _hE₀Meas, _hE₀Full, _hE₀Shift,
    _hSelected, _hShape, hCalibrated⟩
  have hIndexP (ξ : Direction) : ι ξ true = P.tilt ξ := by
    apply Subtype.ext
    exact (hIndex ξ true).trans
      ((oneSidedSupportTilt_val_eq_directionTilt μ g hShape ξ true).trans (P.tilt_eq ξ).symm)
  have hFieldAgreement : ∀ᵐ ω ∂weightLaw μ, ∀ (ξ : Direction) (x y : Lattice),
      P.plus ξ ω x y = Bp (ι ξ true) x y ω := by
    filter_upwards [hCanonicalEquality,
      (mem_ae_iff_prob_eq_one P.measurable_event).mpr P.full_event] with ω hEq hω
    intro ξ x y
    exact (P.canonical_on_event ω hω ξ x y).2.trans
      ((hEq (P.tilt ξ) x y).2.symm.trans (by rw [hIndexP ξ]))
  choose Ω hΩMeas _hΩSub hΩFull _hΩShift hConfined using hCalibrated
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨D, hDense⟩ := TopologicalSpace.exists_dense_seq Direction
  have hFixedAE : ∀ᵐ ω ∂weightLaw μ, ∀ n : ℕ, ω ∈ Ω (D n) := by
    apply ae_all_iff.mpr
    intro n
    exact (mem_ae_iff_prob_eq_one (hΩMeas (D n))).mpr (hΩFull (D n))
  obtain ⟨Eord, hOrdMeas, hOrdFull, _hOrdShift, hOrdSub, hOrder, _, _⟩ :=
    exists_process_order_event μ hμ hmoment g hShape P
  have hCommon : ∀ᵐ ω ∂weightLaw μ,
      ω ∈ Eord ∧ (∀ n : ℕ, ω ∈ Ω (D n)) ∧
        ∀ (ξ : Direction) (x y : Lattice), P.plus ξ ω x y = Bp (ι ξ true) x y ω := by
    filter_upwards [(mem_ae_iff_prob_eq_one hOrdMeas).mpr hOrdFull,
      hFixedAE, hFieldAgreement] with ω hω hFixed hFields
    exact ⟨hω, hFixed, hFields⟩
  obtain ⟨E, hEAE, hEMeas, hESub⟩ := hCommon.exists_measurable_mem
  refine ⟨E, hEMeas, (mem_ae_iff_prob_eq_one hEMeas).mp hEAE,
    fun ω hω => hOrdSub (hESub ω hω).1, ?_⟩
  intro ω hω ξ tieEast u
  have hData := hESub ω hω
  have hPω := hOrdSub hData.1
  have hFace (η : Direction) (sign : Bool) : gFace g η =
      supportFace g.val (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape η sign) := by
    apply Proof.gFace_eq_supportFace μ g hShape
    cases sign with
    | false => exact (GeodesicGeometry.oneSidedSupportTilt_supports_and_extreme μ g.val hShape η).1
    | true => exact (GeodesicGeometry.oneSidedSupportTilt_supports_and_extreme μ g.val hShape η).2.1
  obtain ⟨left, right, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  -- Extend confinement from dense directions to each tie rule of the plus field.
  have hDirected := GeodesicGeometry.isDirectedInto_signedCocyclePath_of_dense
    μ g.val hShape (fun η _ => P.plus η ω)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun η ζ hηζ z => by
      have hCrossOrder := (hOrder ω hData.1 η).2 ζ (by exact_mod_cast hηζ)
      have hWithinOrder := (hOrder ω hData.1 ζ).1
      exact ⟨(hWithinOrder z).1.trans (hCrossOrder z).1,
        (hCrossOrder z).2.trans (hWithinOrder z).2⟩)
    left right (fun η ζ => by
      rw [supportFacesUnion, ← hFace η false, ← hFace η true, Set.union_self]
      exact hInterval η ζ)
    D hDense (by
      intro η hη sign x
      rcases hη with ⟨n, rfl⟩ | hExceptional
      · let π := GeodesicGeometry.signedCocyclePath (P.plus (D n) ω) sign x
        have hLaws := P.cocycles_on_event ω hPω (D n)
        have hSemi := GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
          ω (P.plus (D n) ω) hLaws.2.2.1 hLaws.2.2.2 sign x
        have hCalibration := GeodesicGeometry.signedCocyclePath_calibrated
          ω (P.plus (D n) ω) hLaws.2.2.2 sign x
        have hFixed := hConfined (D n) ω (hData.2.1 n) true x π
          hSemi.1 hSemi.2.1 (by
            intro k
            change Bp (ι (D n) true) (π k) (π (k + 1)) ω = ω (π k)
            rw [← hData.2.2]
            exact hCalibration k)
        have hTarget : IsFaceDirected g (D n) π := by
          change GeodesicGeometry.IsDirectedInto π (Subtype.val '' gFace g (D n))
          rw [hFace (D n) true]
          exact hFixed.2.1
        rw [← hFace (D n) sign]
        exact hTarget
      · change (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape η false).val.1 <
          (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape η true).val.1 at hExceptional
        rw [oneSidedSupportTilt_val_eq_directionTilt μ g hShape η false,
          oneSidedSupportTilt_val_eq_directionTilt μ g hShape η true] at hExceptional
        exact (lt_irrefl _ hExceptional).elim)
    u ξ tieEast
  change GeodesicGeometry.IsDirectedInto _ (Subtype.val '' gFace g ξ)
  rw [hFace ξ tieEast]
  exact hDirected

/--
Both selectors of each branch and every calibrated ray point into the same gradient face, by
plus confinement and reflection (Theorem 3.5(f)).
-/
theorem exists_selected_ray_geometry_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      (∀ (z : Lattice) (ω : WeightEnvironment),
        ω ∈ E → shiftEnvironment z ω ∈ E) ∧
      E ⊆ P.event ∧
      ∀ ω ∈ E, ∀ (ξ : Direction) (u : Lattice),
        (GeodesicGeometry.IsSemiInfiniteGeodesic ω u
            (selectedCocycleGeodesic (branchField P ξ false ω) false u) ∧
          IsFaceDirected g ξ
            (selectedCocycleGeodesic (branchField P ξ false ω) false u)) ∧
        (GeodesicGeometry.IsSemiInfiniteGeodesic ω u
            (selectedCocycleGeodesic (branchField P ξ true ω) true u) ∧
          IsFaceDirected g ξ
            (selectedCocycleGeodesic (branchField P ξ true ω) true u)) ∧
        ∀ plus : Bool, ∀ π : ℕ → Lattice,
          π ∈ fieldGeodesics ω (branchField P ξ plus ω) u →
          GeodesicGeometry.IsSemiInfiniteGeodesic ω u π ∧
            IsFaceDirected g ξ π := by
  classical
  -- It suffices to direct the two selectors of each recovering field.
  obtain ⟨Eplus, hPlusMeas, hPlusFull, hPlusSub, hPlusDirected⟩ :=
    exists_plus_selected_ray_event μ hμ hmoment g hShape P
  obtain ⟨Eref, hRefMeas, hRefFull, _hRefShift, _hRefSub, hReflection⟩ :=
    exists_process_reflection_event μ hμ hmoment g hShape P
  let A := Eref ∩ Eplus ∩ environmentSwap ⁻¹' Eplus
  have hPlusAE := (mem_ae_iff_prob_eq_one hPlusMeas).mpr hPlusFull
  have hReflectedPlusAE := (measurePreserving_environmentSwap μ).quasiMeasurePreserving.ae hPlusAE
  have hAAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ A := by
    filter_upwards [(mem_ae_iff_prob_eq_one hRefMeas).mpr hRefFull,
      hPlusAE, hReflectedPlusAE] with ω hRef hPlus hReflectedPlus
    exact ⟨⟨hRef, hPlus⟩, hReflectedPlus⟩
  obtain ⟨E, hEMeas, hEFull, hEShift, hESub⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ A hAAE
  refine ⟨E, hEMeas, hEFull, hEShift, fun ω hω => hPlusSub (hESub hω).1.2, ?_⟩
  intro ω hω ξ u
  have hA := hESub hω
  have hPω := hPlusSub hA.1.2
  have hLaws := P.cocycles_on_event ω hPω ξ
  have hSemi (plus tieEast : Bool) (x : Lattice) :
      GeodesicGeometry.IsSemiInfiniteGeodesic ω x
        (selectedCocycleGeodesic (branchField P ξ plus ω) tieEast x) := by
    cases plus with
    | false =>
      exact GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
        ω (P.minus ξ ω) hLaws.1 hLaws.2.1 tieEast x
    | true =>
      exact GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
        ω (P.plus ξ ω) hLaws.2.2.1 hLaws.2.2.2 tieEast x
  have hDirected (plus tieEast : Bool) :
      IsFaceDirected g ξ (selectedCocycleGeodesic (branchField P ξ plus ω) tieEast u) := by
    cases plus with
    | true => exact hPlusDirected ω hA.1.2 ξ tieEast u
    | false =>
      -- Reflection reverses the directional side and exchanges both tie rules.
      have hField : (fun a b => P.minus ξ ω a.swap b.swap) =
          P.plus (reflectedDirection ξ) (environmentSwap ω) := by
        funext a b
        simpa only [Prod.swap_swap] using hReflection ω hA.1.1 ξ a.swap b.swap
      have hPath (n : ℕ) :=
        GeodesicGeometry.signedCocyclePath_coordinateSwap (P.minus ξ ω) tieEast u n
      rw [hField] at hPath
      have hReflected := hPlusDirected (environmentSwap ω) hA.2
        (reflectedDirection ξ) (!tieEast) u.swap
      have hBack := is_face_directed_reflection μ hmoment g hShape
        (reflectedDirection ξ) _ hReflected
      change IsFaceDirected g ξ (GeodesicGeometry.signedCocyclePath (P.minus ξ ω) tieEast u)
      simpa only [reflectedDirection_involutive, selectedCocycleGeodesic,
        hPath, Prod.swap_swap] using hBack
  refine ⟨⟨hSemi false false u, hDirected false false⟩,
    ⟨hSemi true true u, hDirected true true⟩, ?_⟩
  intro plus π hπ
  let B : RecoveringCocycle ω := by
    cases plus with
    | false => exact ⟨branchField P ξ false ω, hLaws.1, hLaws.2.1⟩
    | true => exact ⟨branchField P ξ true ω, hLaws.2.2.1, hLaws.2.2.2⟩
  have hField : B.val = branchField P ξ plus ω := by cases plus <;> rfl
  rw [← hField] at hπ
  obtain ⟨hStart, hRay, hCal⟩ := (Proof.mem_fieldGeodesics_iff ω B u π).mp hπ
  have hπSemi := Proof.isSemiInfiniteGeodesic_of_isBusemannGeodesic
    ω B u π ⟨hStart, hRay, hCal⟩
  -- Trap the calibrated ray between the two selectors of this same field.
  have hBetween := calibrated_ray_between_recovering_paths ω B.val B.property.2 u π hRay hStart hCal
  rw [hField] at hBetween
  exact ⟨hπSemi, is_face_directed_of_between_rays μ hμ hmoment g hShape ξ u π
    (selectedCocycleGeodesic (branchField P ξ plus ω) false u)
    (selectedCocycleGeodesic (branchField P ξ plus ω) true u) hStart hRay
    (hSemi plus false u).1 (hSemi plus false u).2.1 (hDirected plus false)
    (hSemi plus true u).1 (hSemi plus true u).2.1 (hDirected plus true) hBetween⟩

end LPP.NoThreeGeodesics
