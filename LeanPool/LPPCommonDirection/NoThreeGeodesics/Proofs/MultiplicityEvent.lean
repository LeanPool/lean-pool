/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.OrdinaryRayFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DeterministicTieMultiplicity
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.TwoExtremalGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionAndMultiplicity
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Axes
import Mathlib.Tactic

/-!
# A common event for geodesic multiplicity

The jump-direction, continuity-direction, and extremal-ray conclusions hold together on one
invariant event of probability one. This combines the four assertions of Theorem 4.2 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem axis_ray_mem_geodesics (ω : WeightEnvironment) (u : Lattice)
    (east : Bool) : axisRay u east ∈ 𝒢[ω,u] := by
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u (axisRay u east)
  rcases u with ⟨u₁, u₂⟩
  cases east with
  | false =>
      refine ⟨by simp [axisRay], ?_, ?_⟩
      · intro n
        right
        ext <;> simp [axisRay, Nat.cast_succ, ← add_assoc]
      · intro m N _hN
        refine ⟨(0, N), horizontalFirst (axisRay (u₁, u₂) false m) (0, N), by simp, ?_, ?_⟩
        · intro i
          have hVertex := Path.vertex_vertical
            (horizontalFirst (axisRay (u₁, u₂) false m) (0, N)) i
          simpa [axisRay, Nat.cast_add, ← add_assoc] using hVertex
        · rw [pathWeight_vertical, lastPassage_vertical]
  | true =>
      refine ⟨by simp [axisRay], ?_, ?_⟩
      · intro n
        left
        ext <;> simp [axisRay, Nat.cast_succ, ← add_assoc]
      · intro m N _hN
        refine ⟨(N, 0), horizontalFirst (axisRay (u₁, u₂) true m) (N, 0), by simp, ?_, ?_⟩
        · intro i
          have hVertex := Path.vertex_horizontal
            (horizontalFirst (axisRay (u₁, u₂) true m) (N, 0)) i
          simpa [axisRay, Nat.cast_add, ← add_assoc] using hVertex
        · rw [pathWeight_horizontal, lastPassage_horizontal]

private theorem ordinary_ray_eq_axis_of_not_nontrivial
    (ω : WeightEnvironment) (u : Lattice) (π : ℕ → Lattice)
    (hπ : π ∈ 𝒢[ω,u]) (hNontrivial : ¬ IsNontrivialRay π) :
    π = axisRay u false ∨ π = axisRay u true := by
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  rcases u with ⟨u₁, u₂⟩
  rcases hπ with ⟨hStart, hSteps, _⟩
  by_cases hEast : ∃ n, π (n + 1) = π n + e₁
  · have hNoNorth : ¬∃ n, π (n + 1) = π n + e₂ := by
      intro hNorth
      exact hNontrivial ⟨hEast, hNorth⟩
    have hAllEast (n : ℕ) : π (n + 1) = π n + e₁ := by
      rcases hSteps n with hEastStep | hNorthStep
      · exact hEastStep
      · exact False.elim (hNoNorth ⟨n, hNorthStep⟩)
    have hRayEq : ∀ n, π n = axisRay (u₁, u₂) true n := by
      intro n
      induction n with
      | zero =>
          rw [hStart]
          ext <;> simp [axisRay]
      | succ n ih =>
          rw [hAllEast n, ih]
          ext
          · simp [axisRay, Nat.cast_succ]
            omega
          · simp [axisRay, Nat.cast_succ]
    right
    funext n
    exact hRayEq n
  · have hAllNorth (n : ℕ) : π (n + 1) = π n + e₂ := by
      rcases hSteps n with hEastStep | hNorthStep
      · exact False.elim (hEast ⟨n, hEastStep⟩)
      · exact hNorthStep
    have hRayEq : ∀ n, π n = axisRay (u₁, u₂) false n := by
      intro n
      induction n with
      | zero =>
          rw [hStart]
          ext <;> simp [axisRay]
      | succ n ih =>
          rw [hAllNorth n, ih]
          ext
          · simp [axisRay, Nat.cast_succ]
          · simp [axisRay, Nat.cast_succ]
            omega
    left
    funext n
    exact hRayEq n

private theorem selected_branch_ray_mem_geodesics
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment)
    (hω : ω ∈ P.event) (ξ : Direction) (plus : Bool) (u : Lattice) :
    selectedCocycleGeodesic (branchField P ξ plus ω) plus u ∈ 𝒢[ω,u] := by
  cases plus with
  | false =>
      let B := busemannCocycle P ⟨ω, hω⟩ ξ false
      have hRay := GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
        ω B.val B.property.1 B.property.2 false u
      change GeodesicGeometry.IsSemiInfiniteGeodesic ω u
        (GeodesicGeometry.signedCocyclePath B.val false u)
      exact hRay
  | true =>
      let B := busemannCocycle P ⟨ω, hω⟩ ξ true
      have hRay := GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
        ω B.val B.property.1 B.property.2 true u
      change GeodesicGeometry.IsSemiInfiniteGeodesic ω u
        (GeodesicGeometry.signedCocyclePath B.val true u)
      exact hRay


/--
Theorem 4.2: one invariant event of probability one carries all four multiplicity conclusions.
-/
theorem exists_invariant_multiplicity_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (E₂ : Set WeightEnvironment)
    (hE₂meas : MeasurableSet E₂)
    (hE₂full : weightLaw μ E₂ = 1)
    (_hE₂inv : ∀ (z : Lattice) (ω : WeightEnvironment),
      shiftEnvironment z ω ∈ E₂ ↔ ω ∈ E₂) :
    Nonempty (MultiplicityEvent P E₂) := by
  classical
  have h_face_directed_geodesics_eq_extremes :=
    face_directed_geodesics_eq_extremes μ hμ hneg hpos g hShape P
  have hJumpNoTies :=
    Proof.jump_directions_have_no_ties μ hμ hneg hpos g hShape P
  have hContinuityMultiplicity :=
    Proof.continuity_direction_multiplicity μ hμ hneg hpos g hShape P
  -- Intersect the given event with the process event and ordinary-ray event.
  obtain ⟨AOrd, hAOrdMeas, hAOrdFull, hOrdinary⟩ :=
    exists_ordinary_ray_face_event μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos) g hShape
  have hE₂AE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ E₂ :=
    (mem_ae_iff_prob_eq_one hE₂meas).2 hE₂full
  have hPAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).2 P.full_event
  have hOrdAE := (mem_ae_iff_prob_eq_one hAOrdMeas).2 hAOrdFull
  let good : Set WeightEnvironment := {ω |
    ω ∈ E₂ ∧ ω ∈ P.event ∧ ω ∈ AOrd ∧
      (∀ ξ ∈ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω),
        ∀ (plus : Bool) (x : Lattice),
          ¬HasTie (branchField P ξ plus ω) x) ∧
      (∀ ξ : Direction,
        ξ ∉ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω) →
        (∀ x y : Lattice,
          HasTie (B⁻[P, ξ] ω) x → HasTie (B⁻[P, ξ] ω) y →
          antidiagonalLevel x = antidiagonalLevel y) ∧
        (∀ u : Lattice, HasAtMostTwo (faceDirectedGeodesics ω g ξ u))) ∧
      (∀ (ξ : Direction) (u : Lattice),
        faceDirectedGeodesics ω g ξ u =
          {leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} ∧
        HasAtMostTwo (faceDirectedGeodesics ω g ξ u))}
  have hGoodAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ good := by
    filter_upwards [hE₂AE, hPAE, hOrdAE,
      hJumpNoTies,
      hContinuityMultiplicity,
      h_face_directed_geodesics_eq_extremes] with ω hE₂ hP hOrd hJump hCont hFace
    exact ⟨hE₂, hP, hOrd, hJump, hCont, hFace⟩
  -- Take the measurable invariant core only after all conclusions are together.
  obtain ⟨C, hCMeas, hCFull, hCForward, hCsubset⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ good hGoodAE
  have hCInv (z : Lattice) (ω : WeightEnvironment) :
      shiftEnvironment z ω ∈ C ↔ ω ∈ C := by
    constructor
    · intro hShift
      have hBack := hCForward (-z) (shiftEnvironment z ω) hShift
      simpa [shiftEnvironment, LPPDifferentiability.environmentTranslationEquiv]
        using hBack
    · exact hCForward z ω
  refine ⟨{
    event := C
    measurable_event := hCMeas
    full_event := by simpa only [weightLaw] using hCFull
    subset_main_event := ?_
    subset_process_event := ?_
    invariant_event := hCInv
    conclusions := ?_ }⟩
  · intro ω hω
    have hωGood := hCsubset hω
    change ω ∈ E₂ ∧ _ at hωGood
    exact hωGood.1
  · intro ω hω
    have hωGood := hCsubset hω
    change ω ∈ E₂ ∧ ω ∈ P.event ∧ _ at hωGood
    exact hωGood.2.1
  · intro ω hω
    have hωGood := hCsubset hω
    change ω ∈ E₂ ∧ ω ∈ P.event ∧ ω ∈ AOrd ∧ _ at hωGood
    rcases hωGood with ⟨_, hP, hAOrd, hJump, hCont, hFace⟩
    -- Jump directions have unique calibrated rays by deterministic no-tie uniqueness.
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ξ hξ
      refine ⟨?_, ?_⟩
      · exact hJump ξ hξ
      · intro u plus
        cases plus with
        | false =>
            let B := busemannCocycle P ⟨ω, hP⟩ ξ false
            have hNoTie : ∀ x, ¬HasTie B.val x := by
              intro x
              change ¬HasTie (branchField P ξ false ω) x
              exact hJump ξ hξ false x
            have hUnique := field_geodesics_eq_singleton_of_no_ties ω B u hNoTie
            simpa [selectedCocycleGeodesic, B, busemannCocycle, branchField]
              using hUnique
        | true =>
            let B := busemannCocycle P ⟨ω, hP⟩ ξ true
            have hNoTie : ∀ x, ¬HasTie B.val x := by
              intro x
              change ¬HasTie (branchField P ξ true ω) x
              exact hJump ξ hξ true x
            have hUnique := field_geodesics_eq_singleton_of_no_ties ω B u hNoTie
            simpa [selectedCocycleGeodesic, B, busemannCocycle, branchField]
              using hUnique
    -- At continuity directions, retain the simultaneous one-level tie clause.
    · intro ξ hξ
      exact (hCont ξ hξ).1
    -- The extremal-ray result identifies every geodesic in the face with one of its two extremes.
    · exact hFace
    -- Split ordinary rays into axes and nontrivial rays in a gradient face.
    · intro u
      ext π
      constructor
      · intro hπ
        by_cases hNontrivial : IsNontrivialRay π
        · obtain ⟨ξ, hDirected⟩ := hOrdinary ω hAOrd u π hπ hNontrivial
          have hFaceMem : π ∈ faceDirectedGeodesics ω g ξ u := ⟨hπ, hDirected⟩
          rw [(hFace ξ u).1] at hFaceMem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hFaceMem
          simp only [Set.mem_union]
          right
          simp only [allExtremalGeodesics, Set.mem_ofPred_eq]
          rcases hFaceMem with hLeft | hRight
          · exact ⟨ξ, Or.inl hLeft⟩
          · exact ⟨ξ, Or.inr hRight⟩
        · rcases ordinary_ray_eq_axis_of_not_nontrivial ω u π hπ hNontrivial with
            hNorth | hEast
          · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact Or.inl (Or.inl hNorth)
          · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact Or.inl (Or.inr hEast)
      · intro hπ
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          allExtremalGeodesics, Set.mem_ofPred_eq] at hπ
        rcases hπ with hAxes | hExtremal
        · rcases hAxes with hNorth | hEast
          · rw [hNorth]
            exact axis_ray_mem_geodesics ω u false
          · rw [hEast]
            exact axis_ray_mem_geodesics ω u true
        · rcases hExtremal with ⟨ξ, hLeft | hRight⟩
          · rw [hLeft]
            simpa [leftmostGeodesic, branchField] using
              selected_branch_ray_mem_geodesics P ω hP ξ false u
          · rw [hRight]
            simpa [rightmostGeodesic, branchField] using
              selected_branch_ray_mem_geodesics P ω hP ξ true u

end LPP.NoThreeGeodesics
