/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PhysicalPassageLimitEvent
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
public import LeanPool.LPPCommonDirection.Busemann.Moments.CocycleSwapTransport
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionalTargets
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.DirectionalLimits
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.CoordinateSwapCocycles
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentAxes
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageReflection
import Mathlib.Tactic

/-!
# Coordinate reflection of Busemann branches

Coordinate reflection reverses direction order and exchanges the two Busemann branches. The
identification holds on one invariant event, including at random jump directions, and supports
Theorem 3.5(f) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.NoThreeGeodesics

/-- Coordinate reflection of an interior direction, used in Theorem 3.5(f). -/
abbrev reflectedDirection (ξ : Direction) : Direction :=
  Moments.swapInteriorDirection ξ

/-- Reflection twice returns the direction, as used in Theorem 3.5(f). -/
@[simp] theorem reflectedDirection_involutive (ξ : Direction) :
    reflectedDirection (reflectedDirection ξ) = ξ := Subtype.ext (Prod.swap_swap ξ.val)

private theorem reflectedDirection_lt (ξ η : Direction) :
    (reflectedDirection ξ).val.1 < (reflectedDirection η).val.1 ↔ η.val.1 < ξ.val.1 := by
  change ξ.val.2 < η.val.2 ↔ η.val.1 < ξ.val.1
  exact_mod_cast (show (ξ.val.2 : ℝ) < (η.val.2 : ℝ) ↔
    (η.val.1 : ℝ) < (ξ.val.1 : ℝ) by
      constructor <;> intro h <;> linarith only [ξ.property.2.2, η.property.2.2, h])

private theorem directionTilt_reflectedDirection
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) (ξ : Direction) :
    directionTilt g (reflectedDirection ξ) = (directionTilt g ξ).swap := by
  let h := GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ false
  have hSupport : SupportsAt g.val ξ h.val :=
    (GeodesicGeometry.oneSidedSupportTilt_supports_and_extreme μ g.val hShape ξ).1
  have hSym :=
    (expected_rate_shape_axes_and_symmetry_of_absolute_moment μ hmoment g.val
      (GeodesicGeometry.expected_rate_shape_of_shape_function
        μ hmoment g.val hShape)).1
  -- Reflect the supporting plane and its contact point.
  have hReflected : SupportsAt g.val (reflectedDirection ξ) h.val.swap := by
    simpa only [hSym] using
      (Moments.supportsAt_swap_iff g.val ξ h.val).mpr hSupport
  let hR : SupportTilt g.val := ⟨h.val.swap, reflectedDirection ξ, hReflected⟩
  have hValue := support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1
    (reflectedDirection ξ) hR hReflected
  exact hValue.symm.trans (congrArg Prod.swap
    (oneSidedSupportTilt_val_eq_directionTilt μ g hShape ξ false))

/--
Reflection carries a gradient face to the reflected gradient face (`eq:face`, Theorem 3.5(f)).
-/
theorem gFace_reflectedDirection
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) (ξ η : Direction) :
    reflectedDirection η ∈ gFace g (reflectedDirection ξ) ↔ η ∈ gFace g ξ := by
  change shapeGradient g (reflectedDirection η) = shapeGradient g (reflectedDirection ξ) ↔
    shapeGradient g η = shapeGradient g ξ
  rw [← directionTilt_eq_iff_shapeGradient_eq, ← directionTilt_eq_iff_shapeGradient_eq,
    directionTilt_reflectedDirection μ hmoment g hShape η,
    directionTilt_reflectedDirection μ hmoment g hShape ξ]
  exact ⟨fun h => by simpa only [Prod.swap_swap] using congrArg Prod.swap h,
    congrArg Prod.swap⟩

/-- Reflecting a face-directed ray reflects its face (Theorem 3.5(f)). -/
theorem is_face_directed_reflection
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (π : ℕ → Lattice) (hπ : IsFaceDirected g ξ π) :
    IsFaceDirected g (reflectedDirection ξ) (fun n => (π n).swap) := by
  intro η hη
  -- Swap a cluster point back to the original ray.
  have hSwap : Continuous (fun z : ℝ × ℝ => z.swap) := continuous_swap
  have hOriginal := hη.continuousAt_comp hSwap.continuousAt
  simp only [Function.comp_def, Prod.swap] at hOriginal
  obtain ⟨q, ⟨ζ, hζ, rfl⟩, hq⟩ := hπ η.swap hOriginal
  refine ⟨(reflectedDirection ζ).val,
    ⟨reflectedDirection ζ, (gFace_reflectedDirection μ hmoment g hShape ξ ζ).mpr hζ, rfl⟩,
    ?_⟩
  exact congrArg Prod.swap hq

private theorem exists_process_sided_limits_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ C : Set WeightEnvironment, MeasurableSet C ∧ weightLaw μ C = 1 ∧ C ⊆ P.event ∧
      ∀ ω ∈ C, ∀ (ξ : Direction) (x y : Lattice),
        Tendsto (fun ζ => P.plus ζ ω x y)
          (nhdsWithin ξ {ζ : Direction | ζ.val.1 < ξ.val.1}) (𝓝 (P.minus ξ ω x y)) ∧
        Tendsto (fun ζ => P.plus ζ ω x y)
          (nhdsWithin ξ {ζ : Direction | ξ.val.1 < ζ.val.1}) (𝓝 (P.plus ξ ω x y)) := by
  rcases P.canonical.1 with ⟨hAgreement, _, _, _, _, hLimits⟩
  obtain ⟨ι, hι, C, hCMeas, hCFull, hLeft, hRight⟩ :=
    GeodesicGeometry.exists_canonical_directional_limits_event μ hμ hmoment
      g.val hShape P.minusTiltField P.plusTiltField hAgreement hLimits
  have hIndex (ξ : Direction) (sign : Bool) : ι ξ sign = P.tilt ξ := by
    apply Subtype.ext
    exact (hι ξ sign).trans
      ((oneSidedSupportTilt_val_eq_directionTilt μ g hShape ξ sign).trans (P.tilt_eq ξ).symm)
  have hField (ω : WeightEnvironment) (hω : ω ∈ P.event)
      (ξ : Direction) (sign : Bool) (x y : Lattice) :
      GeodesicGeometry.directionalBusemannField P.minusTiltField P.plusTiltField
        ι ξ sign x y ω = busemannBranch P ξ sign ω x y := by
    cases sign with
    | false => exact (hIndex ξ false ▸ (P.canonical_on_event ω hω ξ x y).1).symm
    | true => exact (hIndex ξ true ▸ (P.canonical_on_event ω hω ξ x y).2).symm
  refine ⟨C ∩ P.event, hCMeas.inter P.measurable_event, ?_, Set.inter_subset_right, ?_⟩
  · have hCAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ C :=
      (mem_ae_iff_prob_eq_one hCMeas).mpr hCFull
    exact (Measure.measure_inter_eq_of_ae hCAE).trans P.full_event
  · intro ω hω ξ x y
    have hL := hLeft ω hω.1 ξ true x y
    have hR := hRight ω hω.1 ξ true x y
    simp_rw [hField ω hω.2] at hL hR
    exact ⟨hL, hR⟩

/--
On one measurable invariant full event, every minus field is the reflected plus field, including
at random jump directions (Theorem 3.5(c) and (f)).
-/
theorem exists_process_reflection_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      (∀ (z : Lattice) (ω : WeightEnvironment), ω ∈ E → shiftEnvironment z ω ∈ E) ∧
      E ⊆ P.event ∩ environmentSwap ⁻¹' P.event ∧
      ∀ ω ∈ E, ∀ (ξ : Direction) (x y : Lattice),
        P.minus ξ ω x y =
          P.plus (reflectedDirection ξ) (environmentSwap ω) x.swap y.swap := by
  classical
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨D, hDense⟩ := TopologicalSpace.exists_dense_seq Direction
  obtain ⟨C, hCMeas, hCFull, hCSub, hLimits⟩ :=
    exists_process_sided_limits_event μ hμ hmoment g hShape P
  -- Keep passage limits at a dense set and its reflection on the same event.
  choose Ω hΩMeas _hΩSub hΩFull _hΩShift hPassage using
    fun ξ => exists_passage_limit_event_of_absolute_moment
      μ hμ hmoment g hShape P ξ
  have hReferences : ∀ᵐ ω ∂weightLaw μ, ∀ (n : ℕ) (sign : Bool),
      ω ∈ Ω (if sign then reflectedDirection (D n) else D n) := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro sign
    exact (mem_ae_iff_prob_eq_one (hΩMeas _)).mpr (hΩFull _)
  have hBase : ∀ᵐ ω ∂weightLaw μ,
      ω ∈ C ∧ ∀ (n : ℕ) (sign : Bool),
        ω ∈ Ω (if sign then reflectedDirection (D n) else D n) := by
    have hCAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ C :=
      (mem_ae_iff_prob_eq_one hCMeas).mpr hCFull
    exact hCAE.and hReferences
  obtain ⟨A, hAAE, _hAMeas, hA⟩ := hBase.exists_measurable_mem
  have hReflectedAE := (measurePreserving_environmentSwap μ).quasiMeasurePreserving.ae hAAE
  let S : Set WeightEnvironment := {ω |
    ω ∈ P.event ∧ environmentSwap ω ∈ P.event ∧
    ∀ (ξ : Direction) (x y : Lattice), P.minus ξ ω x y =
      P.plus (reflectedDirection ξ) (environmentSwap ω) x.swap y.swap}
  have hSAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ S := by
    -- Intersect the countable reference event with its reflected preimage.
    filter_upwards [hAAE, hReflectedAE] with ω hω hRω
    have hOriginal := hA ω hω
    have hReflected := hA (environmentSwap ω) hRω
    refine ⟨hCSub hOriginal.1, hCSub hReflected.1, ?_⟩
    have hDenseEquality (n : ℕ) (x y : Lattice) :
        P.plus (D n) ω x y =
          P.plus (reflectedDirection (D n)) (environmentSwap ω) x.swap y.swap := by
      have hL := hPassage (D n) ω (by simpa using hOriginal.2 n false)
        (directionalTarget (0, 0) (D n))
        (directionalTarget_is_face_directed_sequence g (0, 0) (D n)) x y
      have hR := hPassage (reflectedDirection (D n)) (environmentSwap ω)
        (by simpa using hReflected.2 n true)
        (directionalTarget (0, 0) (reflectedDirection (D n)))
        (directionalTarget_is_face_directed_sequence g (0, 0)
          (reflectedDirection (D n))) x.swap y.swap
      have hSequence (k : ℕ) :
          reachablePassageDifference (environmentSwap ω) x.swap y.swap
              (directionalTarget (0, 0) (reflectedDirection (D n)) k) =
            reachablePassageDifference ω x y (directionalTarget (0, 0) (D n) k) :=
        reachablePassageDifference_reflection ω x y
          (directionalTarget (0, 0) (D n) k)
      exact tendsto_nhds_unique hL (hR.congr hSequence)
    intro ξ x y
    -- Approach the left face endpoint; reflection approaches its right side.
    obtain ⟨left, right, _hCompact, hInterval⟩ :=
      gFace_compact_endpoint_maps μ hμ hmoment g hShape
    have hBounds := (hInterval ξ ξ).mp (show ξ ∈ gFace g ξ from rfl)
    have hLeftFace : left ξ ∈ gFace g ξ :=
      (hInterval ξ (left ξ)).mpr ⟨le_rfl, hBounds.1.trans hBounds.2⟩
    obtain ⟨i, hiSide, hiLim⟩ :=
      GeodesicGeometry.exists_dense_directions_from_left D hDense (left ξ)
    have hLeftApproach : Tendsto (fun n => D (i n)) atTop
        (nhdsWithin (left ξ) {ζ : Direction | ζ.val.1 < (left ξ).val.1}) :=
      tendsto_nhdsWithin_iff.mpr ⟨hiLim, Eventually.of_forall hiSide⟩
    have hRightApproach : Tendsto (fun n => reflectedDirection (D (i n))) atTop
        (nhdsWithin (reflectedDirection (left ξ))
          {ζ : Direction | (reflectedDirection (left ξ)).val.1 < ζ.val.1}) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨Moments.continuous_swapInteriorDirection.continuousAt.tendsto.comp hiLim, ?_⟩
      exact Eventually.of_forall fun n => (reflectedDirection_lt _ _).mpr (hiSide n)
    have hLeftLimit := ((hLimits ω hOriginal.1 (left ξ) x y).1).comp hLeftApproach
    have hRightLimit := ((hLimits (environmentSwap ω) hReflected.1
      (reflectedDirection (left ξ)) x.swap y.swap).2).comp hRightApproach
    have hEndpointEquality : P.minus (left ξ) ω x y =
        P.plus (reflectedDirection (left ξ)) (environmentSwap ω) x.swap y.swap := by
      exact tendsto_nhds_unique hLeftLimit
        (hRightLimit.congr fun n => (hDenseEquality (i n) x y).symm)
    have hOriginalFace := busemann_branches_constant_on_face P ω (hCSub hOriginal.1)
      ξ (left ξ) hLeftFace
    have hReflectedFace := busemann_branches_constant_on_face P (environmentSwap ω)
      (hCSub hReflected.1) (reflectedDirection ξ) (reflectedDirection (left ξ))
      ((gFace_reflectedDirection μ hmoment g hShape ξ (left ξ)).mpr hLeftFace)
    exact (congrFun (congrFun hOriginalFace.1 x) y).trans
      (hEndpointEquality.trans (congrFun (congrFun hReflectedFace.2 x.swap) y.swap).symm)
  -- Take the invariant measurable core after proving the identity for all directions.
  obtain ⟨E, hEMeas, hEFull, hEShift, hESub⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ S hSAE
  exact ⟨E, hEMeas, hEFull, hEShift,
    fun ω hω => ⟨(hESub hω).1, (hESub hω).2.1⟩,
    fun ω hω => (hESub hω).2.2⟩

end LPP.NoThreeGeodesics
