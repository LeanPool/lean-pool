/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DeterministicTieMultiplicity
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicGeometryAgreement
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.BusemannCalibrationTheorems
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionAndMultiplicity
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.OrdinaryRayExtrema
import Mathlib.Tactic

/-!
# Two extremal geodesics exhaust a face

For a continuous weight law, every geodesic directed into a fixed gradient face is one of its
two selected extremes. This proves Theorem 4.2(c) of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Theorem 4.2(c): every face-directed geodesic is one of the selected extremes. -/
theorem face_directed_geodesics_eq_extremes
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ, ∀ (ξ : Direction) (u : Lattice),
      faceDirectedGeodesics ω g ξ u =
        {leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} ∧
        HasAtMostTwo (faceDirectedGeodesics ω g ξ u) := by
  classical
  have hAllBusemann :=
    Proof.all_directed_geodesics_are_busemann μ hμ hneg hpos g hShape P
  have hJumpNoTies :=
    Proof.jump_directions_have_no_ties μ hμ hneg hpos g hShape P
  have hContinuityMultiplicity :=
    Proof.continuity_direction_multiplicity μ hμ hneg hpos g hShape P
  have h_exists_ordinary_ray_extrema_event :=
    exists_ordinary_ray_extrema_event μ hμ hneg hpos g hShape P
  obtain ⟨Ω₂, h₂, hΩ₂Meas, hΩ₂Full, _hΩ₂Invariant, hMain⟩ :=
    hAllBusemann
  obtain ⟨E, hEMeas, hEFull, _hESubset, hExtrema⟩ :=
    h_exists_ordinary_ray_extrema_event
  have hΩ₂AE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Ω₂ :=
    (mem_ae_iff_prob_eq_one hΩ₂Meas).2 hΩ₂Full
  have hEAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEMeas).2 hEFull
  -- Intersect the common full-measure events before fixing a direction and root.
  filter_upwards [hΩ₂AE, hJumpNoTies,
    hContinuityMultiplicity, hEAE]
    with ω hω₂ hNoTieEvent hContinuity hE
  intro ξ u
  have hEvent : ω ∈ P.event := h₂ hω₂
  obtain ⟨hLeftMem, hRightMem, hSandwich⟩ := hExtrema ω hE ξ u
  have hLeftPair : leftmostGeodesic P ω ξ u ∈ 𝒢[ω,u] ∧
      IsFaceDirected g ξ (leftmostGeodesic P ω ξ u) := by
    exact hLeftMem
  have hRightPair : rightmostGeodesic P ω ξ u ∈ 𝒢[ω,u] ∧
      IsFaceDirected g ξ (rightmostGeodesic P ω ξ u) := by
    exact hRightMem
  have hPairSubset :
      {leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} ⊆
        faceDirectedGeodesics ω g ξ u :=
    Set.pair_subset hLeftMem hRightMem
  -- At a jump, the main theorem puts each ray in a branch with no ties.
  by_cases hJump :
      ξ ∈ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω)
  · have hNoTieMinus : ∀ x, ¬HasTie (B⁻[P, ξ] ω) x := by
      intro x hx
      exact hNoTieEvent ξ hJump false x (by simpa [branchField] using hx)
    have hNoTiePlus : ∀ x, ¬HasTie (B⁺[P, ξ] ω) x := by
      intro x hx
      exact hNoTieEvent ξ hJump true x (by simpa [branchField] using hx)
    have hMainSubset : faceDirectedGeodesics ω g ξ u ⊆
        {leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} := by
      intro π hπ
      change π ∈ 𝒢[ω,u] ∧ IsFaceDirected g ξ π at hπ
      rcases hMain ω hω₂ ξ u π hπ.1 hπ.2 with hMinus | hPlus
      · let C := busemannCocycle P ⟨ω, hEvent⟩ ξ false
        have hRaw : C.val = B⁻[P, ξ] ω := by
          rfl
        have hNoTie : ∀ x, ¬HasTie C.val x := by
          intro x hx
          exact hNoTieMinus x (by simpa only [hRaw] using hx)
        have hField := field_geodesics_eq_singleton_of_no_ties ω C u hNoTie
        have hMember : π ∈ fieldGeodesics ω C.val u :=
          (Proof.mem_fieldGeodesics_iff ω C u π).2 hMinus
        rw [hField.2] at hMember
        have hPath : π = GeodesicGeometry.signedCocyclePath C.val false u :=
          Set.mem_singleton_iff.mp hMember
        have hSelected :
            GeodesicGeometry.signedCocyclePath C.val false u =
              leftmostGeodesic P ω ξ u := by
          rfl
        rw [hPath, hSelected]
        simp
      · let C := busemannCocycle P ⟨ω, hEvent⟩ ξ true
        have hRaw : C.val = B⁺[P, ξ] ω := by
          rfl
        have hNoTie : ∀ x, ¬HasTie C.val x := by
          intro x hx
          exact hNoTiePlus x (by simpa only [hRaw] using hx)
        have hField := field_geodesics_eq_singleton_of_no_ties ω C u hNoTie
        have hMember : π ∈ fieldGeodesics ω C.val u :=
          (Proof.mem_fieldGeodesics_iff ω C u π).2 hPlus
        rw [hField.2] at hMember
        have hPath : π = GeodesicGeometry.signedCocyclePath C.val false u :=
          Set.mem_singleton_iff.mp hMember
        have hPathEq := hField.1
        have hSelected :
            GeodesicGeometry.signedCocyclePath C.val true u =
              rightmostGeodesic P ω ξ u := by
          rfl
        have hπRight : π = rightmostGeodesic P ω ξ u :=
          hPath.trans (hPathEq.symm.trans hSelected)
        rw [hπRight]
        simp
    exact ⟨Set.Subset.antisymm hMainSubset hPairSubset,
      ⟨leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u, hMainSubset⟩⟩
  · have hAtMost := (hContinuity ξ hJump).2 u
    obtain ⟨ρ₁, ρ₂, hCover⟩ := hAtMost
    have hContinuitySubset : faceDirectedGeodesics ω g ξ u ⊆
        {leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} := by
      by_cases hEqual : leftmostGeodesic P ω ξ u = rightmostGeodesic P ω ξ u
      -- The extrema sandwich forces the horizontal coordinates to coincide.
      · intro π hπ
        change π ∈ 𝒢[ω,u] ∧ IsFaceDirected g ξ π at hπ
        have hFirst (n : ℕ) :
            (π n).1 = (leftmostGeodesic P ω ξ u n).1 := by
          have hBounds := hSandwich π hπ n
          have hPiLeLeft :
              (π n).1 ≤ (leftmostGeodesic P ω ξ u n).1 := by
            simpa only [hEqual] using hBounds.2
          exact le_antisymm hPiLeLeft hBounds.1
        have hPath : π = leftmostGeodesic P ω ξ u := by
          funext n
          have hπLevel := Proof.semiInfiniteGeodesic_level ω u π hπ.1 n
          have hLeftLevel := Proof.semiInfiniteGeodesic_level ω u
            (leftmostGeodesic P ω ξ u) hLeftPair.1 n
          have hSecond : (π n).2 = (leftmostGeodesic P ω ξ u n).2 := by
            have hFirstEq := hFirst n
            have hLevel : (π n).1 + (π n).2 =
                (leftmostGeodesic P ω ξ u n).1 +
                  (leftmostGeodesic P ω ξ u n).2 := by
              simpa only [antidiagonalLevel] using hπLevel.trans hLeftLevel.symm
            omega
          exact Prod.ext (hFirst n) hSecond
        rw [hPath]
        simp
      -- Distinct extremes already fill the two-path bound from continuity.
      · have hExtremesEq :
            ({leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} :
              Set (ℕ → Lattice)) = ({ρ₁, ρ₂} : Set (ℕ → Lattice)) := by
          have hPairIntoCover :
              ({leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} :
                Set (ℕ → Lattice)) ⊆ ({ρ₁, ρ₂} : Set (ℕ → Lattice)) :=
            hPairSubset.trans hCover
          have hNontrivial :
              ({leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} :
                Set (ℕ → Lattice)).Nontrivial :=
            Set.nontrivial_pair hEqual
          rcases (Set.subset_pair_iff_eq
            (s := ({leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} :
              Set (ℕ → Lattice))) (x := ρ₁) (y := ρ₂)).mp hPairIntoCover with
            hEmpty | hLeft | hRight | hPair
          · exact (hNontrivial.ne_empty hEmpty).elim
          · exact (hNontrivial.ne_singleton hLeft).elim
          · exact (hNontrivial.ne_singleton hRight).elim
          · exact hPair
        rw [← hExtremesEq] at hCover
        exact hCover
    exact ⟨Set.Subset.antisymm hContinuitySubset hPairSubset,
      ⟨leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u,
        hContinuitySubset⟩⟩

end LPP.NoThreeGeodesics
