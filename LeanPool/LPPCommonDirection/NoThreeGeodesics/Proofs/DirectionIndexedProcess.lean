/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.CommonEvent
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.JointMeasurability
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport

/-!
# Busemann processes indexed by direction

The tilt-indexed Busemann process gives jointly measurable fields indexed by direction on one
common event. These fields are unique almost surely and constant on each gradient face. This
supports Theorem 3.5 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry

namespace LPP.NoThreeGeodesics

private theorem measurable_direction_environment_lattice_field
    (F : Direction → WeightEnvironment → Lattice → Lattice → ℝ)
    (hF : ∀ x y, Measurable (fun p : Direction × WeightEnvironment => F p.1 p.2 x y)) :
    Measurable (fun p : Direction × WeightEnvironment × Lattice × Lattice =>
      let (ξ, ω, x, y) := p
      F ξ ω x y) := by
  have hGrouped : Measurable
      (fun p : (Lattice × Lattice) × (Direction × WeightEnvironment) =>
        F p.2.1 p.2.2 p.1.1 p.1.2) := by
    apply measurable_from_prod_countable_right
    intro xy
    exact hF xy.1 xy.2
  have hRearrange : Measurable
      (fun p : Direction × WeightEnvironment × Lattice × Lattice =>
        (p.2.2, (p.1, p.2.1))) :=
    measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)
  exact hGrouped.comp hRearrange

/-- The canonical tilt-indexed process gives jointly measurable direction-indexed fields on one
common event (`eq:app-dirindex`). -/
theorem exists_direction_indexed_busemann_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    Nonempty (DirectionIndexedBusemannProcess μ g) := by
  obtain ⟨Bm, Bp, hAgreement, hClass, hMean, hWithin, hCross, hLimits,
      hRealization, hUnique, ι, hι, hJoint⟩ :=
    LPP.GeodesicGeometry.exists_unique_jointly_measurable_directional_process
      μ hμ hmoment g.val hShape
  -- The recovering fields, means, order, and limits define the tilt-indexed process.
  have hTiltProcess : IsTiltIndexedBusemannProcess μ Bm Bp :=
    ⟨hAgreement, hClass, hMean, hWithin, hCross, hLimits⟩
  have hCanonical : IsCanonicalBusemannProcess μ Bm Bp := by
    exact ⟨hTiltProcess, hRealization, fun Bm' Bp' hOther =>
      hUnique Bm' Bp' hOther⟩
  -- Both support choices encode the same direction tilt (`eq:app-dirindex`).
  have hGradient := oneSidedSupportTilt_val_eq_directionTilt μ g hShape
  have hSameIndex (ξ : Direction) : ι ξ false = ι ξ true := by
    apply Subtype.ext
    calc
      (ι ξ false).val = (oneSidedSupportTilt μ g.val hShape ξ false).val := hι ξ false
      _ = directionTilt g ξ := hGradient ξ false
      _ = (oneSidedSupportTilt μ g.val hShape ξ true).val := (hGradient ξ true).symm
      _ = (ι ξ true).val := (hι ξ true).symm
  let B : Direction → Bool → WeightEnvironment → LatticeField := fun ξ plusBranch ω x y =>
    LPP.GeodesicGeometry.directionalBusemannField Bm Bp ι ξ plusBranch x y ω
  obtain ⟨C, hCMeas, hCFull, hCShift, hCCov, hCAdd, hCRecovery, _, _⟩ :=
    LPP.GeodesicGeometry.Canonical.exists_directional_common_event
      μ hμ hmoment g.val hShape Bm Bp hTiltProcess ι hι
  -- The two sign fields use the same canonical tilt at every direction.
  have hTiltEq (ξ : Direction) : (ι ξ false).val = directionTilt g ξ :=
    (hι ξ false).trans (hGradient ξ false)
  refine ⟨{
    minusTiltField := Bm
    plusTiltField := Bp
    canonical := hCanonical
    tilt := fun ξ => ι ξ false
    tilt_eq := hTiltEq
    minus := fun ξ ω x y => B ξ false ω x y
    plus := fun ξ ω x y => B ξ true ω x y
    measurable_minus := ?_
    measurable_plus := ?_
    event := C
    measurable_event := hCMeas
    full_event := hCFull
    invariant_event := ?_
    canonical_on_event := ?_
    cocycles_on_event := ?_
    covariance_on_event := ?_
  }⟩
  · exact measurable_direction_environment_lattice_field
      (fun ξ ω x y =>
        LPP.GeodesicGeometry.directionalBusemannField Bm Bp ι ξ false x y ω)
      (fun x y => hJoint false x y)
  · exact measurable_direction_environment_lattice_field
      (fun ξ ω x y =>
        LPP.GeodesicGeometry.directionalBusemannField Bm Bp ι ξ true x y ω)
      (fun x y => hJoint true x y)
  · intro z ω
    constructor
    · intro hω
      have hBack : environmentTranslationEquiv (-z)
          (environmentTranslationEquiv z ω) = ω := by
        funext u
        simp
      have hReverse := hCShift (-z) (environmentTranslationEquiv z ω) hω
      rw [hBack] at hReverse
      exact hReverse
    · exact hCShift z ω
  · intro ω _ ξ x y
    constructor
    · change Bm (ι ξ false) x y ω = Bm (ι ξ false) x y ω
      rfl
    · change Bp (ι ξ true) x y ω = Bp (ι ξ false) x y ω
      rw [hSameIndex ξ]
  · intro ω hω ξ
    have hMinus := hCAdd ω hω ξ false
    have hPlus := hCAdd ω hω ξ true
    have hMinusRecovery := hCRecovery ω hω ξ false
    have hPlusRecovery := hCRecovery ω hω ξ true
    change isAdditive (fun x y => B ξ false ω x y) ∧
      recoversEnvironment ω (B ξ false ω) ∧
      isAdditive (fun x y => B ξ true ω x y) ∧
      recoversEnvironment ω (B ξ true ω)
    exact ⟨hMinus, hMinusRecovery, hPlus, hPlusRecovery⟩
  · intro ω hω ξ x y z
    exact ⟨hCCov ω hω ξ false x y z, hCCov ω hω ξ true x y z⟩

/-- Any two canonical representations agree at every direction and lattice pair on one event,
`eq:app-dirindex`. -/
theorem ae_eq_of_canonical_direction_indexed_processes
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : DifferentiableShape)
    (P Q : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ, ∀ (ξ : Direction) (x y : Lattice),
      P.minus ξ ω x y = Q.minus ξ ω x y ∧
      P.plus ξ ω x y = Q.plus ξ ω x y := by
  have hUnique := P.canonical.2.2 Q.minusTiltField Q.plusTiltField Q.canonical.1
  have hPEvent : ∀ᵐ ω ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).mpr P.full_event
  have hQEvent : ∀ᵐ ω ∂weightLaw μ, ω ∈ Q.event :=
    (mem_ae_iff_prob_eq_one Q.measurable_event).mpr Q.full_event
  -- Intersect tilt-wise uniqueness with both process events.
  filter_upwards [hUnique, hPEvent, hQEvent] with ω hFields hP hQ
  intro ξ x y
  -- Match the direction indices, then identify each field with its canonical representative.
  have hTilt : P.tilt ξ = Q.tilt ξ := by
    apply Subtype.ext
    rw [P.tilt_eq ξ, Q.tilt_eq ξ]
  obtain ⟨hPMinus, hPPlus⟩ := P.canonical_on_event ω hP ξ x y
  obtain ⟨hQMinus, hQPlus⟩ := Q.canonical_on_event ω hQ ξ x y
  have hMinusFields := hFields (P.tilt ξ) x y
  constructor
  · calc
      P.minus ξ ω x y = P.minusTiltField (P.tilt ξ) x y ω := hPMinus
      _ = Q.minusTiltField (P.tilt ξ) x y ω := hMinusFields.1.symm
      _ = Q.minusTiltField (Q.tilt ξ) x y ω := by rw [hTilt]
      _ = Q.minus ξ ω x y := hQMinus.symm
  · calc
      P.plus ξ ω x y = P.plusTiltField (P.tilt ξ) x y ω := hPPlus
      _ = Q.plusTiltField (P.tilt ξ) x y ω := hMinusFields.2.symm
      _ = Q.plusTiltField (Q.tilt ξ) x y ω := by rw [hTilt]
      _ = Q.plus ξ ω x y := hQPlus.symm

/-- The Busemann branches are constant on each gradient face, with the same representatives at
every lattice pair (`eq:face-const`). -/
theorem busemann_branches_constant_on_face
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ω : WeightEnvironment) (hω : ω ∈ P.event)
    (ξ ζ : Direction) (hFace : ζ ∈ gFace g ξ) :
    P.minus ξ ω = P.minus ζ ω ∧ P.plus ξ ω = P.plus ζ ω := by
  -- A gradient fibre has one canonical tilt index.
  have hTilt : P.tilt ζ = P.tilt ξ := by
    apply Subtype.ext
    rw [P.tilt_eq ζ, P.tilt_eq ξ]
    exact (directionTilt_eq_iff_shapeGradient_eq g ζ ξ).mpr hFace
  constructor
  · funext x y
    rw [(P.canonical_on_event ω hω ξ x y).1,
      (P.canonical_on_event ω hω ζ x y).1, hTilt]
  · funext x y
    rw [(P.canonical_on_event ω hω ξ x y).2,
      (P.canonical_on_event ω hω ζ x y).2, hTilt]

end LPP.NoThreeGeodesics
