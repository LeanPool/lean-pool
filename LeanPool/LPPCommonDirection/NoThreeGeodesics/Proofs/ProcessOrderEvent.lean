/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.CommonEvent
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
import Mathlib.Tactic

/-!
# A common order event for Busemann branches

On one invariant event of probability one, the branches are ordered across directions and
constant on gradient faces. The two signs also agree throughout every nondegenerate face, as in
Theorem 3.5(a) and (b) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private theorem exists_dense_direction_in_face
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (q : ℕ → Direction) (hq : DenseRange q)
    (center lower upper : Direction)
    (hLower : lower ∈ gFace g center) (hUpper : upper ∈ gFace g center)
    (hlt : lower.val.1 < upper.val.1) :
    ∃ n, q n ∈ gFace g center := by
  -- The compact-face interval contains every direction between its members.
  obtain ⟨faceLeft, faceRight, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  have hLowerBounds := (hInterval center lower).mp hLower
  have hUpperBounds := (hInterval center upper).mp hUpper
  -- Dense directions approach the lower member from its right.
  obtain ⟨i, hiSide, hiLim⟩ :=
    GeodesicGeometry.exists_dense_directions_from_right q hq lower
  have hcoord :=
    ((continuous_fst.comp continuous_subtypeVal).tendsto lower).comp hiLim
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hcoord).2 upper.val.1 hlt).exists
  have hBounds :
      (faceLeft center).val.1 ≤ (q (i n)).val.1 ∧
        (q (i n)).val.1 ≤ (faceRight center).val.1 := by
    exact ⟨le_trans hLowerBounds.1 (le_of_lt (hiSide n)),
      le_trans (le_of_lt hn) hUpperBounds.2⟩
  exact ⟨i n, (hInterval center (q (i n))).mpr hBounds⟩

/--
Theorem 3.5(a) and (b), `eq:face-const`: one measurable invariant full event for a given process
carries within and cross direction order, constancy on every gradient face, and sign agreement
throughout each nondegenerate face.
-/
theorem exists_process_order_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      (∀ (z : Lattice) (ω : WeightEnvironment),
        shiftEnvironment z ω ∈ E ↔ ω ∈ E) ∧
      E ⊆ P.event ∧
      (∀ ω ∈ E, ∀ ξ : Direction,
        cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω) ∧
        ∀ ζ : Direction, (ξ.val.1 : ℝ) < (ζ.val.1 : ℝ) →
          cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω)) ∧
      (∀ ω ∈ E, ∀ ξ ζ : Direction, ζ ∈ gFace g ξ →
        P.minus ξ ω = P.minus ζ ω ∧ P.plus ξ ω = P.plus ζ ω) ∧
      (∀ ω ∈ E, ∀ ξ : Direction,
        (∃ ζ : Direction, ζ ≠ ξ ∧ ζ ∈ gFace g ξ) →
        ∀ η ∈ gFace g ξ, P.minus η ω = P.plus η ω) := by
  classical
  -- Dense representatives prove that the nondegenerate gradient faces are countable.
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Direction
  let faces : Set (Set Direction) :=
    {F | ∃ ξ : Direction, F = gFace g ξ ∧
      ∃ ζ : Direction, ζ ≠ ξ ∧ ζ ∈ gFace g ξ}
  have hFacesCountable : faces.Countable := by
    apply (Set.countable_range (fun n => gFace g (q n))).mono
    rintro F ⟨ξ, rfl, ζ, hNe, hζ⟩
    have hCoordNe : (ξ.val.1 : ℝ) ≠ (ζ.val.1 : ℝ) := by
      intro h
      exact hNe (interiorDirection_eq_of_first_coordinate h.symm)
    have hRepresentative : ∃ n, q n ∈ gFace g ξ := by
      rcases lt_or_gt_of_ne hCoordNe with hLt | hGt
      · exact exists_dense_direction_in_face μ hμ hmoment g hShape q hq
          ξ ξ ζ rfl hζ (by exact_mod_cast hLt)
      · exact exists_dense_direction_in_face μ hμ hmoment g hShape q hq
          ξ ζ ξ hζ rfl (by exact_mod_cast hGt)
    obtain ⟨n, hn⟩ := hRepresentative
    refine ⟨n, ?_⟩
    ext η
    change (shapeGradient g η = shapeGradient g (q n)) ↔
      (shapeGradient g η = shapeGradient g ξ)
    rw [show shapeGradient g (q n) = shapeGradient g ξ from hn]
  have : Countable faces := hFacesCountable.to_subtype
  let faceDirection : faces → Direction := fun F => Classical.choose F.property
  have hFaceDirection (F : faces) : F.val = gFace g (faceDirection F) :=
    (Classical.choose_spec F.property).1
  let ι : Direction → Bool → CoalescingTilt μ := fun ξ _ => P.tilt ξ
  have hι : ∀ (ξ : Direction) (supportRight : Bool),
      (ι ξ supportRight).val =
        (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ supportRight).val := by
    intro ξ supportRight
    dsimp only [ι]
    rw [P.tilt_eq ξ]
    exact (oneSidedSupportTilt_val_eq_directionTilt μ g hShape ξ supportRight).symm
  -- Reuse the canonical common event for all algebra and order clauses.
  obtain ⟨C, hCMeas, hCFull, hCForward, _hCov, _hAdd, _hRecover,
      hWithin, hCross⟩ :=
    GeodesicGeometry.Canonical.exists_directional_common_event μ hμ hmoment
      g.val hShape P.minusTiltField P.plusTiltField P.canonical.1 ι hι
  let faceSigns : Set WeightEnvironment :=
    ⋂ F : faces, fixedDirectionSignEvent P (faceDirection F)
  have hFaceSignsMeas : MeasurableSet faceSigns := by
    exact MeasurableSet.iInter fun F =>
      (Proof.fixed_direction_sign_agreement P (faceDirection F)).1
  have hFaceSignsAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ faceSigns := by
    have hAll : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
        ∀ F : faces, ω ∈ fixedDirectionSignEvent P (faceDirection F) := by
      apply ae_all_iff.mpr
      intro F
      exact (mem_ae_iff_prob_eq_one
        (Proof.fixed_direction_sign_agreement P (faceDirection F)).1).2
        (Proof.fixed_direction_sign_agreement P (faceDirection F)).2.1
    filter_upwards [hAll] with ω hω
    exact Set.mem_iInter.mpr hω
  have hCInv (z : Lattice) (ω : WeightEnvironment) :
      shiftEnvironment z ω ∈ C ↔ ω ∈ C := by
    constructor
    · intro h
      have h' := hCForward (-z) (shiftEnvironment z ω) h
      simpa [shiftEnvironment, LPPDifferentiability.environmentTranslationEquiv]
        using h'
    · exact hCForward z ω
  have hFaceSignsInv (z : Lattice) (ω : WeightEnvironment) :
      shiftEnvironment z ω ∈ faceSigns ↔ ω ∈ faceSigns := by
    simp only [faceSigns, Set.mem_iInter]
    constructor
    · intro h F
      exact ((Proof.fixed_direction_sign_agreement P (faceDirection F)).2.2.1 z ω).mp (h F)
    · intro h F
      exact ((Proof.fixed_direction_sign_agreement P (faceDirection F)).2.2.1 z ω).mpr (h F)
  let Ω₀ : Set WeightEnvironment := P.event ∩ (C ∩ faceSigns)
  have hEMeas : MeasurableSet Ω₀ := by
    exact P.measurable_event.inter (hCMeas.inter hFaceSignsMeas)
  have hEAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ Ω₀ := by
    have hPAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ P.event :=
      (mem_ae_iff_prob_eq_one P.measurable_event).2 P.full_event
    have hCAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ C :=
      (mem_ae_iff_prob_eq_one hCMeas).2 (by simpa only [weightLaw] using hCFull)
    filter_upwards [hPAE, hCAE, hFaceSignsAE] with ω hP hC hSigns
    exact ⟨hP, ⟨hC, hSigns⟩⟩
  have hEFull : weightLaw μ Ω₀ = 1 :=
    (mem_ae_iff_prob_eq_one hEMeas).mp hEAE
  have hEInv (z : Lattice) (ω : WeightEnvironment) :
      shiftEnvironment z ω ∈ Ω₀ ↔ ω ∈ Ω₀ := by
    change (shiftEnvironment z ω ∈ P.event ∧
        (shiftEnvironment z ω ∈ C ∧ shiftEnvironment z ω ∈ faceSigns)) ↔
      (ω ∈ P.event ∧ (ω ∈ C ∧ ω ∈ faceSigns))
    constructor
    · rintro ⟨hP, hC, hSigns⟩
      exact ⟨(P.invariant_event z ω).mp hP,
        ⟨(hCInv z ω).mp hC, (hFaceSignsInv z ω).mp hSigns⟩⟩
    · rintro ⟨hP, hC, hSigns⟩
      exact ⟨(P.invariant_event z ω).mpr hP,
        ⟨(hCInv z ω).mpr hC, (hFaceSignsInv z ω).mpr hSigns⟩⟩
  refine ⟨Ω₀, hEMeas, hEFull, hEInv, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    exact hω.1
  · intro ω hω ξ
    have hP := hω.1
    have hC := hω.2.1
    have hSameDirection : cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω) := by
      intro x
      have hAt := hWithin ω hC ξ x
      have hAt' :
          P.plusTiltField (P.tilt ξ) x (x + (1, 0)) ω ≤
            P.minusTiltField (P.tilt ξ) x (x + (1, 0)) ω ∧
          P.minusTiltField (P.tilt ξ) x (x + (0, 1)) ω ≤
            P.plusTiltField (P.tilt ξ) x (x + (0, 1)) ω := by
        simpa [ι, GeodesicGeometry.directionalBusemannField] using hAt
      have hMinusEast := P.canonical_on_event ω hP ξ x (x + (1, 0))
      have hPlusEast := P.canonical_on_event ω hP ξ x (x + (1, 0))
      have hMinusNorth := P.canonical_on_event ω hP ξ x (x + (0, 1))
      have hPlusNorth := P.canonical_on_event ω hP ξ x (x + (0, 1))
      exact ⟨
        calc
          P.plus ξ ω x (x + (1, 0)) =
              P.plusTiltField (P.tilt ξ) x (x + (1, 0)) ω := hPlusEast.2
          _ ≤ P.minusTiltField (P.tilt ξ) x (x + (1, 0)) ω := hAt'.1
          _ = P.minus ξ ω x (x + (1, 0)) := hMinusEast.1.symm,
        calc
          P.minus ξ ω x (x + (0, 1)) =
              P.minusTiltField (P.tilt ξ) x (x + (0, 1)) ω := hMinusNorth.1
          _ ≤ P.plusTiltField (P.tilt ξ) x (x + (0, 1)) ω := hAt'.2
          _ = P.plus ξ ω x (x + (0, 1)) := hPlusNorth.2.symm⟩
    refine ⟨hSameDirection, ?_⟩
    intro ζ hξζ x
    have hAt := hCross ω hC ξ ζ hξζ x
    have hAt' :
        P.minusTiltField (P.tilt ζ) x (x + (1, 0)) ω ≤
          P.plusTiltField (P.tilt ξ) x (x + (1, 0)) ω ∧
        P.plusTiltField (P.tilt ξ) x (x + (0, 1)) ω ≤
          P.minusTiltField (P.tilt ζ) x (x + (0, 1)) ω := by
      simpa [ι, GeodesicGeometry.directionalBusemannField] using hAt
    have hPlusEast := P.canonical_on_event ω hP ξ x (x + (1, 0))
    have hMinusEast := P.canonical_on_event ω hP ζ x (x + (1, 0))
    have hPlusNorth := P.canonical_on_event ω hP ξ x (x + (0, 1))
    have hMinusNorth := P.canonical_on_event ω hP ζ x (x + (0, 1))
    exact ⟨
      calc
        P.minus ζ ω x (x + (1, 0)) =
            P.minusTiltField (P.tilt ζ) x (x + (1, 0)) ω := hMinusEast.1
        _ ≤ P.plusTiltField (P.tilt ξ) x (x + (1, 0)) ω := hAt'.1
        _ = P.plus ξ ω x (x + (1, 0)) := hPlusEast.2.symm,
      calc
        P.plus ξ ω x (x + (0, 1)) =
            P.plusTiltField (P.tilt ξ) x (x + (0, 1)) ω := hPlusNorth.2
        _ ≤ P.minusTiltField (P.tilt ζ) x (x + (0, 1)) ω := hAt'.2
        _ = P.minus ζ ω x (x + (0, 1)) := hMinusNorth.1.symm⟩
  · intro ω hω ξ ζ hFace
    exact busemann_branches_constant_on_face P ω hω.1 ξ ζ hFace
  · intro ω hω ξ hNondeg η hη
    -- One fixed-direction agreement event is assigned to each nondegenerate face.
    let F : faces := ⟨gFace g ξ, ξ, rfl, hNondeg⟩
    have hBranches_eq := (Set.mem_iInter.mp hω.2.2) F |>.2
    change P.minus (faceDirection F) ω = P.plus (faceDirection F) ω at hBranches_eq
    have hηFace : η ∈ gFace g (faceDirection F) := by
      rw [← hFaceDirection F]
      exact hη
    have hFields := busemann_branches_constant_on_face P ω hω.1
      (faceDirection F) η hηFace
    exact hFields.1.symm.trans (hBranches_eq.trans hFields.2)

end LPP.NoThreeGeodesics
