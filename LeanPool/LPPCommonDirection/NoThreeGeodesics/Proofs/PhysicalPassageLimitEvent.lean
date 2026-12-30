/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageLimitMeasurability
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ComparisonCocycleIdentification
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionSqueeze
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import LeanPool.LPPCommonDirection.LPP_Foundations.Shape.Uniqueness
import Mathlib.Tactic

/-!
# Passage limits on the environment space

For each fixed direction, one invariant event of probability one carries passage limits along
every sequence directed into its face. The event is chosen before the sequence, as required in
Theorem 3.4 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/--
For each fixed direction there is a measurable invariant full event in the process's event where
every face-directed target sequence gives the prescribed passage limits (Theorem 3.4,
`eq:buslim`). The event is chosen before the sequences, which may consequently depend on the
environment.
-/
theorem exists_passage_limit_event_of_absolute_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hMoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    ∃ Ωξ : Set WeightEnvironment,
      MeasurableSet Ωξ ∧ Ωξ ⊆ P.event ∧ weightLaw μ Ωξ = 1 ∧
        (∀ (z : Lattice) (ω : WeightEnvironment),
          shiftEnvironment z ω ∈ Ωξ ↔ ω ∈ Ωξ) ∧
        ∀ ω ∈ Ωξ, ∀ v : ℕ → Lattice,
          IsFaceDirectedSequence g ξ v → ∀ x y : Lattice,
            Tendsto (fun n => reachablePassageDifference ω x y (v n)) atTop
              (𝓝 (fixedDirectionBusemann P ξ ω x y)) := by
  -- Construct the coupled family and identify its shape with the given shape.
  obtain ⟨g₀, Q, Bm, Bp, hL, hR, faceLeft, faceRight, C,
      hShape₀, _hRate₀, hQProb, hMarginal, hShift, hMeasm, hMeasp,
      hBackward, hInt, hMeans, hCMeas, hCProb, _hCShift, hOnC,
      hRec, _hWithin, _hCross, hBelow, hAbove, _hContinuity,
      hBranch, hExtreme, hInterval, hSqueeze⟩ :=
    exists_coupled_busemann_process_and_fixed_direction_squeeze μ hμ hMoment
  have hShapeEq : g₀ = g.val :=
    shapeCandidates_eq μ g₀ g.val hShape₀.1 hShape.1 hShape₀.2.1 hShape.2.1
      hShape₀.2.2.2 hShape.2.2.2
  subst g₀
  let : IsProbabilityMeasure Q := ⟨hQProb⟩
  have hIdentification := comparison_family_eq_canonical hμ hMoment hShape P
    Q Bm Bp hMarginal hShift hMeasm hMeasp hBackward hInt
    (fun h => ⟨(hMeans h 0).1, (hMeans h 0).2.1,
      (hMeans h 0).2.2.1, (hMeans h 0).2.2.2⟩)
    C hCMeas hCProb hOnC hRec hBelow hAbove
  obtain ⟨E, hEMeas, _hESub, hEProb, hLimits⟩ :=
    fixed_direction_limits_of_coupled_squeeze hμ hMoment g hShape
      Q Bm Bp hL hR faceLeft faceRight hExtreme hInterval C
      (fun s hs h x y z => (hOnC s hs h x y z).2.2.2)
      hBranch hSqueeze ξ
  -- The nested endpoint support used by the squeeze also supports the original direction.
  have hUnion (η : Direction) :
      supportFacesUnion g.val (hL η) (hR η) = gFace g η := by
    rw [supportFacesUnion,
      ← Proof.gFace_eq_supportFace μ g hShape η (hL η) (hExtreme η).1,
      ← Proof.gFace_eq_supportFace μ g hShape η (hR η) (hExtreme η).2.1,
      Set.union_self]
  have hRightFace (η : Direction) : faceRight η ∈ gFace g η := by
    have hSelf : η ∈ supportFacesUnion g.val (hL η) (hR η) :=
      Or.inl (hExtreme η).1
    have hBounds := (hInterval η η).mp hSelf
    rw [← hUnion η]
    exact (hInterval η (faceRight η)).mpr ⟨hBounds.1.trans hBounds.2, le_rfl⟩
  have hNestedFace : faceRight (faceRight ξ) ∈ gFace g ξ :=
    (hRightFace (faceRight ξ)).trans (hRightFace ξ)
  have hSupport : SupportsAt g.val ξ (hR (faceRight (faceRight ξ))).val := by
    change ξ ∈ supportFace g.val (hR (faceRight (faceRight ξ)))
    rw [← show gFace g (faceRight (faceRight ξ)) =
        supportFace g.val (hR (faceRight (faceRight ξ))) from
      Proof.gFace_eq_supportFace μ g hShape _ _ (hExtreme _).2.1]
    exact hNestedFace.symm
  let A : Set WeightEnvironment := {ω | ∀ v : ℕ → Lattice,
    IsFaceDirectedSequence g ξ v → ∀ x y : Lattice,
      Tendsto (fun n => finiteTargetDifference ω v x y n) atTop
        (𝓝 (fixedDirectionBusemann P ξ ω x y))}
  have hAMeas : MeasurableSet A :=
    measurableSet_face_directed_passage_limits μ hμ hMoment g hShape P ξ
  have hProjection : MeasurePreserving processEnvironment Q (weightLaw μ) :=
    ⟨measurable_fst, hMarginal⟩
  have hAE : ∀ᵐ s ∂Q, s ∈ E := (mem_ae_iff_prob_eq_one hEMeas).mpr hEProb
  have hPullback : ∀ᵐ s ∂Q, processEnvironment s ∈ A := by
    filter_upwards [hAE, hIdentification] with s hs hID
    intro v hv x y
    have hLimit := hLimits s hs v hv x y
    rw [(hID ξ (hR (faceRight (faceRight ξ))) hSupport x y).2] at hLimit
    exact hLimit
  -- Transfer only the countably tested measurable event through the marginal map.
  have hAFull : ∀ᵐ ω ∂weightLaw μ, ω ∈ A := by
    have hMapped := (ae_map_iff hProjection.measurable.aemeasurable hAMeas).mpr hPullback
    rwa [hMarginal] at hMapped
  have hPFull : ∀ᵐ ω ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).mpr P.full_event
  have hSign := Proof.fixed_direction_sign_agreement P ξ
  have hSignFull : ∀ᵐ ω ∂weightLaw μ, ω ∈ fixedDirectionSignEvent P ξ :=
    (mem_ae_iff_prob_eq_one hSign.1).mpr hSign.2.1
  have hIntersection : ∀ᵐ ω ∂weightLaw μ,
      ω ∈ P.event ∩ A ∩ fixedDirectionSignEvent P ξ := by
    filter_upwards [hPFull, hAFull, hSignFull] with ω hP hA hAgreement
    exact ⟨⟨hP, hA⟩, hAgreement⟩
  -- Take the invariant core of the passage, process, and fixed-direction agreement events.
  obtain ⟨Ωξ, hΩMeas, hΩProb, hΩShift, hΩSub⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ
      (P.event ∩ A ∩ fixedDirectionSignEvent P ξ) hIntersection
  refine ⟨Ωξ, hΩMeas, fun ω hω => (hΩSub hω).1.1, hΩProb, ?_, ?_⟩
  · intro z ω
    constructor
    · intro hω
      have hUndo : shiftEnvironment (-z) (shiftEnvironment z ω) = ω :=
        (environmentTranslationEquiv z).left_inv ω
      simpa only [hUndo] using hΩShift (-z) (shiftEnvironment z ω) hω
    · exact hΩShift z ω
  · intro ω hω v hv x y
    have hLimit := (hΩSub hω).1.2 v hv x y
    change Tendsto (fun n => finiteTargetDifference ω v x y n) atTop
      (𝓝 (fixedDirectionBusemann P ξ ω x y))
    exact hLimit

/--
The positive- and negative-part moment assumptions imply the absolute moment needed for the
passage-limit event (Theorem 3.4, `eq:buslim`).
-/
theorem exists_fixed_direction_passage_limit_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    ∃ Ωξ : Set WeightEnvironment,
      MeasurableSet Ωξ ∧ Ωξ ⊆ P.event ∧ weightLaw μ Ωξ = 1 ∧
        (∀ (z : Lattice) (ω : WeightEnvironment),
          shiftEnvironment z ω ∈ Ωξ ↔ ω ∈ Ωξ) ∧
        ∀ ω ∈ Ωξ, ∀ v : ℕ → Lattice,
          IsFaceDirectedSequence g ξ v → ∀ x y : Lattice,
            Tendsto (fun n => reachablePassageDifference ω x y (v n)) atTop
              (𝓝 (fixedDirectionBusemann P ξ ω x y)) := by
  exact exists_passage_limit_event_of_absolute_moment μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) g hShape P ξ

end LPP.NoThreeGeodesics
