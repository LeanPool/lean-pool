/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseDifferentiabilityTilts
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.AtomlessFiniteGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SplitRayOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageCrossing
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SignedPathSteps
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates

/-!
# The unique direction of an initial split

The signed competition threshold produces two geodesics with opposite first steps. Finite-path
uniqueness and face separation exclude an initial split at every other direction. This supports
Remark 4.4(2) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem face_right_lt_of_singleton
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hInterval : ∀ ξ η : Direction,
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (ξ c : Direction) (hFace : 𝒰[g, c] = {c})
    (hξc : ξ.val.1 < c.val.1) :
    (right ξ).val.1 < c.val.1 := by
  by_contra hnot
  have hBounds := (hInterval ξ ξ).mp (show ξ ∈ 𝒰[g, ξ] by rfl)
  have hcInFace : c ∈ 𝒰[g, ξ] :=
    (hInterval ξ c).mpr ⟨hBounds.1.trans (le_of_lt hξc), le_of_not_gt hnot⟩
  have hGrad : shapeGradient g c = shapeGradient g ξ := hcInFace
  have hξInC : ξ ∈ 𝒰[g, c] := by
    change shapeGradient g ξ = shapeGradient g c
    exact hGrad.symm
  have hEq : ξ = c := by
    rw [hFace] at hξInC
    simpa only [Set.mem_singleton_iff] using hξInC
  have hCoord : ξ.val.1 = c.val.1 := congrArg (fun d : Direction => d.val.1) hEq
  exact (ne_of_lt hξc) hCoord

private theorem face_left_gt_of_singleton
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hInterval : ∀ ξ η : Direction,
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (ξ c : Direction) (hFace : 𝒰[g, c] = {c})
    (hξc : c.val.1 < ξ.val.1) :
    c.val.1 < (left ξ).val.1 := by
  by_contra hnot
  have hBounds := (hInterval ξ ξ).mp (show ξ ∈ 𝒰[g, ξ] by rfl)
  have hcInFace : c ∈ 𝒰[g, ξ] :=
    (hInterval ξ c).mpr ⟨le_of_not_gt hnot, hξc.le.trans hBounds.2⟩
  have hGrad : shapeGradient g c = shapeGradient g ξ := hcInFace
  have hξInC : ξ ∈ 𝒰[g, c] := by
    change shapeGradient g ξ = shapeGradient g c
    exact hGrad.symm
  have hEq : ξ = c := by
    rw [hFace] at hξInC
    simpa only [Set.mem_singleton_iff] using hξInC
  have hCoord : ξ.val.1 = c.val.1 := congrArg (fun d : Direction => d.val.1) hEq
  exact (ne_of_gt hξc) hCoord

section ThresholdGeometry

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
variable (hμ : NotAPointMass μ)
variable (hneg : HasNegativePartMomentAbove μ 2)
variable (hpos : HasPositivePartMomentAbove μ 4)
variable (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
variable (P : DirectionIndexedBusemannProcess μ g)
variable (ω : WeightEnvironment)

private theorem threshold_direction_gives_split
    (hωCtx : ω ∈ P.event)
    (c : Direction) (y : Lattice)
    (hNorth : selectedCocycleGeodesic (branchField P c false ω) false y ∈
      faceDirectedGeodesics ω g c y)
    (hEast : selectedCocycleGeodesic (branchField P c true ω) true y ∈
      faceDirectedGeodesics ω g c y)
    (hMinus : P.minus c ω (y + e₁) (y + e₂) ≤ 0)
    (hPlus : 0 ≤ P.plus c ω (y + e₁) (y + e₂)) :
    HasInitialSplit ω g c y := by
  -- The threshold signs force the two selected paths to take opposite first steps.
  have hLaws := P.cocycles_on_event ω hωCtx c
  have hMinusFirst := signedCocyclePath_north_of_diagonal_nonpos
    (branchField P c false ω) hLaws.1 y hMinus
  have hPlusFirst := signedCocyclePath_east_of_diagonal_nonneg
    (branchField P c true ω) hLaws.2.2.1 y hPlus
  refine ⟨selectedCocycleGeodesic (branchField P c true ω) true y, ?_,
    selectedCocycleGeodesic (branchField P c false ω) false y, ?_, ?_, ?_⟩
  · exact hEast
  · exact hNorth
  · simpa only [selectedCocycleGeodesic] using hPlusFirst
  · simpa only [selectedCocycleGeodesic] using hMinusFirst

private theorem no_split_direction_below_threshold
    (hShapeCtx : IsShapeFunction μ g.val)
    (hωCtx : ω ∈ P.event)
    (hUniqueCtx : ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p))
    (left right : Direction → Direction)
    (hInterval : ∀ ξ η : Direction,
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (c ξ : Direction) (y : Lattice)
    (hSelected : ∀ ζ, selectedCocycleGeodesic (branchField P ζ false ω) false y ∈
      faceDirectedGeodesics ω g ζ y)
    (hFace : 𝒰[g, c] = {c})
    (hBelow : ∀ (ζ : Direction) (plus : Bool), ζ.val.1 < c.val.1 →
      branchField P ζ plus ω (y + e₁) (y + e₂) < 0)
    (hξc : ξ.val.1 < c.val.1)
    (hSplit : HasInitialSplit ω g ξ y) : False := by
  -- A singleton face leaves a strict gap, so choose a differentiable barrier face inside it.
  have hRightLt := face_right_lt_of_singleton g left right hInterval ξ c hFace hξc
  have hcLeOne : (c.val.1 : ℝ) ≤ 1 := by
    have hsum := c.property.2.2
    have hpos : 0 ≤ (c.val.2 : ℝ) := by positivity
    linarith
  obtain ⟨ζ, hζ, _hDiff⟩ :=
    LPP.Busemann.exists_differentiable_direction_between g.val
      hShapeCtx.2.2.1 hShapeCtx.2.1 (right ξ).val.1 c.val.1
      (by positivity) hcLeOne (by exact_mod_cast hRightLt)
  have hζc : ζ.val.1 < c.val.1 := by exact_mod_cast hζ.2
  have hGap := (exterior_face_separation g left right
    (fun η => Set.ext (hInterval η))
    (fun η => (hInterval η η).mp rfl) ξ ζ).2 (by exact_mod_cast hζ.1)
  rcases hSplit with ⟨πEast, hπEast, _πNorth, _hπNorth,
    hπEastFirst, _hπNorthFirst⟩
  rcases hπEast with ⟨hπGeo, hπDir⟩
  obtain ⟨hρGeo, hρDir⟩ := hSelected ζ
  have hLaws := P.cocycles_on_event ω hωCtx ζ
  have hBarrierNegative := hBelow ζ false hζc
  have hρFirst := signedCocyclePath_north_of_diagonal_nonpos
    (branchField P ζ false ω) hLaws.1 y (le_of_lt hBarrierNegative)
  -- Finite uniqueness prevents a later meeting; the barrier then forces the wrong order.
  have hNoMeet := finite_geodesics_no_remeeting ω hUniqueCtx y πEast
    (selectedCocycleGeodesic (branchField P ζ false ω) false y)
    hπGeo hρGeo hπEastFirst hρFirst
  have hOrder := nonmeeting_opposite_paths_order y πEast
    (selectedCocycleGeodesic (branchField P ζ false ω) false y)
    hπGeo.2.1 hρGeo.2.1 hπGeo.1 hρGeo.1 hπEastFirst hρFirst hNoMeet
  obtain ⟨N, hEventually⟩ := eventually_west_of_strict_face_order
    g left right hInterval ω y ξ ζ πEast
    (selectedCocycleGeodesic (branchField P ζ false ω) false y)
    hπGeo hπDir hρGeo hρDir hGap
  have hOpposite := hOrder (N + 1) (by omega)
  have hDirection := hEventually (N + 1) (by omega)
  omega

private theorem no_split_direction_above_threshold
    (hShapeCtx : IsShapeFunction μ g.val)
    (hωCtx : ω ∈ P.event)
    (hUniqueCtx : ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p))
    (left right : Direction → Direction)
    (hInterval : ∀ ξ η : Direction,
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (c ξ : Direction) (y : Lattice)
    (hSelected : ∀ ζ, selectedCocycleGeodesic (branchField P ζ true ω) true y ∈
      faceDirectedGeodesics ω g ζ y)
    (hFace : 𝒰[g, c] = {c})
    (hAbove : ∀ (ζ : Direction) (plus : Bool), c.val.1 < ζ.val.1 →
      0 < branchField P ζ plus ω (y + e₁) (y + e₂))
    (hcξ : c.val.1 < ξ.val.1)
    (hSplit : HasInitialSplit ω g ξ y) : False := by
  -- Above the singleton face, a barrier and the symmetric crossing argument apply.
  have hLeftGt := face_left_gt_of_singleton g left right hInterval ξ c hFace hcξ
  have hcNonneg : (c.val.1 : ℝ) ≥ 0 := by positivity
  obtain ⟨ζ, hζ, _hDiff⟩ :=
    LPP.Busemann.exists_differentiable_direction_between g.val
      hShapeCtx.2.2.1 hShapeCtx.2.1 c.val.1 (left ξ).val.1
      hcNonneg (by
        have hsum := (left ξ).property.2.2
        have hpos : 0 ≤ ((left ξ).val.2 : ℝ) := by positivity
        linarith) (by exact_mod_cast hLeftGt)
  have hcζ : c.val.1 < ζ.val.1 := by exact_mod_cast hζ.1
  have hGap := (exterior_face_separation g left right
    (fun η => Set.ext (hInterval η))
    (fun η => (hInterval η η).mp rfl) ξ ζ).1 (by exact_mod_cast hζ.2)
  rcases hSplit with ⟨_πEast, _hπEast, πNorth, hπNorth,
    _hπEastFirst, hπNorthFirst⟩
  rcases hπNorth with ⟨hπGeo, hπDir⟩
  obtain ⟨hρGeo, hρDir⟩ := hSelected ζ
  have hLaws := P.cocycles_on_event ω hωCtx ζ
  have hBarrierPositive := hAbove ζ true hcζ
  have hρFirst := signedCocyclePath_east_of_diagonal_nonneg
    (branchField P ζ true ω) hLaws.2.2.1 y
    hBarrierPositive.le
  -- Finite uniqueness prevents a later meeting; the barrier then forces the wrong order.
  have hNoMeet := finite_geodesics_no_remeeting ω hUniqueCtx y
    (selectedCocycleGeodesic (branchField P ζ true ω) true y) πNorth
    hρGeo hπGeo hρFirst hπNorthFirst
  have hOrder := nonmeeting_opposite_paths_order y
    (selectedCocycleGeodesic (branchField P ζ true ω) true y) πNorth
    hρGeo.2.1 hπGeo.2.1 hρGeo.1 hπGeo.1 hρFirst hπNorthFirst hNoMeet
  obtain ⟨N, hEventually⟩ := eventually_west_of_strict_face_order
    g left right hInterval ω y ζ ξ
    (selectedCocycleGeodesic (branchField P ζ true ω) true y) πNorth
    hρGeo hρDir hπGeo hπDir hGap
  have hOpposite := hOrder (N + 1) (by omega)
  have hDirection := hEventually (N + 1) (by omega)
  omega

private theorem threshold_split_characterization
    (hShapeCtx : IsShapeFunction μ g.val)
    (hωCtx : ω ∈ P.event)
    (hUniqueCtx : ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p))
    (left right : Direction → Direction)
    (hInterval : ∀ ξ η : Direction,
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (c : Direction) (y : Lattice)
    (hSelected : ∀ ζ tieEast,
      selectedCocycleGeodesic (branchField P ζ tieEast ω) tieEast y ∈
        faceDirectedGeodesics ω g ζ y)
    (hFace : 𝒰[g, c] = {c})
    (hBelow : ∀ (ζ : Direction) (plus : Bool), ζ.val.1 < c.val.1 →
      branchField P ζ plus ω (y + e₁) (y + e₂) < 0)
    (hAbove : ∀ (ζ : Direction) (plus : Bool), c.val.1 < ζ.val.1 →
      0 < branchField P ζ plus ω (y + e₁) (y + e₂))
    (hMinus : P.minus c ω (y + e₁) (y + e₂) ≤ 0)
    (hPlus : 0 ≤ P.plus c ω (y + e₁) (y + e₂)) :
    ∀ ξ : Direction, HasInitialSplit ω g ξ y ↔ ξ = c := by
  have hSplitAtC := threshold_direction_gives_split μ g P ω hωCtx c y
    (hSelected c false) (hSelected c true) hMinus hPlus
  intro ξ
  constructor
  · intro hSplit
    by_cases hξc : ξ.val.1 < c.val.1
    · exact False.elim (no_split_direction_below_threshold μ g P ω hShapeCtx
        hωCtx hUniqueCtx left right hInterval
        c ξ y (fun ζ => hSelected ζ false) hFace hBelow hξc hSplit)
    · by_cases hcξ : c.val.1 < ξ.val.1
      · exact False.elim (no_split_direction_above_threshold μ g P ω hShapeCtx
          hωCtx hUniqueCtx left right hInterval
          c ξ y (fun ζ => hSelected ζ true) hFace hAbove hcξ hSplit)
      · have hCoord : ξ.val.1 = c.val.1 :=
          le_antisymm (le_of_not_gt hcξ) (le_of_not_gt hξc)
        have hEq : ξ = c := interiorDirection_eq_of_first_coordinate (by exact_mod_cast hCoord)
        exact hEq
  · intro hξc
    rw [hξc]
    exact hSplitAtC

end ThresholdGeometry

/-- Remark 4.4(2): the characterized threshold is the unique immediate-split direction. -/
theorem exists_competition_initial_split_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2) (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment, MeasurableSet E ∧ weightLaw μ E = 1 ∧ E ⊆ P.event ∧
      ∀ ω ∈ E, ∀ (y : Lattice) (c : Direction),
      𝒰[g, c] = {c} → (∀ (ζ : Direction) (plus : Bool), ζ.val.1 < c.val.1 →
        branchField P ζ plus ω (y + e₁) (y + e₂) < 0) → (∀ (ζ : Direction) (plus : Bool), c.val.1 <
          ζ.val.1 →
        0 < branchField P ζ plus ω (y + e₁) (y + e₂)) →
      P.minus c ω (y + e₁) (y + e₂) ≤ 0 →
      0 ≤ P.plus c ω (y + e₁) (y + e₂) →
      ∀ ξ : Direction, HasInitialSplit ω g ξ y ↔ ξ = c := by
  classical
  -- Intersect the selected-geodesic and finite-uniqueness events.
  obtain ⟨ESelected, hSelectedMeas, hSelectedFull, _hSelectedInvariant,
    _hSelectedSubset, hSelected⟩ :=
    exists_selected_ray_geometry_event μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos) g hShape P
  have hSelectedAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ ESelected :=
    (mem_ae_iff_prob_eq_one hSelectedMeas).mpr hSelectedFull
  have hPEventAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).mpr P.full_event
  have hUniqueAE : ∀ᵐ ω ∂weightLaw μ, ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p) := by
    filter_upwards [Proof.finite_geodesics_unique_of_no_atoms μ] with ω hω
    intro u d
    exact (hω u d).1
  let S : Set WeightEnvironment := {ω | ω ∈ P.event ∧
    (∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p)) ∧ ω ∈ ESelected}
  have hSAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ S := by
    filter_upwards [hPEventAE, hUniqueAE, hSelectedAE] with ω hP hUnique hGeo
    exact ⟨hP, hUnique, hGeo⟩
  obtain ⟨E, hEMeas, hEFull, _hEInvariant, hESubset⟩ :=
    LPP.GeodesicGeometry.Canonical.exists_invariant_full_subset μ S hSAE
  obtain ⟨left, right, hInterval, _hEqualOrDisjoint, _hTiltSeparation⟩ :=
    Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
  have hIntervalSimple (ξ η : Direction) :
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
    rw [(hInterval ξ).2.1]
    rfl
  -- Apply the split characterization directly to the threshold.
  refine ⟨E, hEMeas, hEFull, ?_, ?_⟩
  · intro ω hω
    exact (hESubset hω).1
  · intro ω hω y c hFace hBelow hAbove hMinus hPlus
    obtain ⟨hP, hUnique, hGeo⟩ := hESubset hω
    have hSelectedAt (ζ : Direction) (tieEast : Bool) :
        selectedCocycleGeodesic (branchField P ζ tieEast ω) tieEast y ∈
          faceDirectedGeodesics ω g ζ y := by
      have hGeometry := hSelected ω hGeo ζ y
      cases tieEast with
      | false => exact hGeometry.1
      | true => exact hGeometry.2.1
    exact threshold_split_characterization μ g P ω hShape hP hUnique
      left right hIntervalSimple c y hSelectedAt hFace hBelow hAbove hMinus hPlus

end LPP.NoThreeGeodesics
