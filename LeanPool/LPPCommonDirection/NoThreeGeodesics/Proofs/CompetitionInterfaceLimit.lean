/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionCutComparisons
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.AtomlessFiniteGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeEndpointContinuity
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPaths
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SignedPathSteps
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceGeometry

/-!
# Convergence of the competition interface

Selected rays in nearby directions bound each finite competition cut. Letting these directions
approach the threshold proves convergence of the normalized interface to that direction. This
supports Remark 4.4(1) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem ray_prefix_color_comparisons
    (ω : WeightEnvironment) (u : Lattice) (m : ℕ) (π : ℕ → Lattice)
    (hm : 0 < m) (hGeo : GeodesicGeometry.IsSemiInfiniteGeodesic ω u π)
    (hUnique : ∀ (v : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : LPPDifferentiability.Path v d => pathWeight ω p))
    (hInterior : u.1 < (π m).1 ∧ u.2 < (π m).2) :
    ∃ k : ℕ,
      k = ((π m).1 - u.1 : ℤ).toNat ∧ 0 < k ∧ k < m ∧
      ((π 1 = u + e₂) →
        passageTo ω (u + e₁) (competitionTarget u m k) ≤
          passageTo ω (u + e₂) (competitionTarget u m k)) ∧
      ((π 1 = u + e₁) →
        passageTo ω (u + e₂) (competitionTarget u m k) <
          passageTo ω (u + e₁) (competitionTarget u m k)) := by
  rcases hGeo with ⟨hStart, _hRay, hSegments⟩
  obtain ⟨d, p, hLength, hTrace, hMax⟩ := hSegments 0 m hm
  have hTraceEnd : p.vertex (Fin.last (d.1 + d.2)) = π m := by
    have h := hTrace (Fin.last (d.1 + d.2))
    simpa [hLength] using h
  have hEndpoint : u + ((d.1 : ℤ), (d.2 : ℤ)) = π m := by
    calc
      u + ((d.1 : ℤ), (d.2 : ℤ)) = π 0 + ((d.1 : ℤ), (d.2 : ℤ)) := by rw [hStart]
      _ = π m := p.finish.symm.trans hTraceEnd
  have hd₁ : (d.1 : ℤ) = (π m).1 - u.1 := by
    have h := congrArg Prod.fst hEndpoint
    simp only [Prod.fst_add] at h
    omega
  have hd₂ : (d.2 : ℤ) = (π m).2 - u.2 := by
    have h := congrArg Prod.snd hEndpoint
    simp only [Prod.snd_add] at h
    omega
  have hd₁pos : 0 < d.1 := by omega
  have hd₂pos : 0 < d.2 := by omega
  let k := d.1
  let a := k - 1
  let b := d.2 - 1
  have ha : 1 + a = k := by dsimp [a]; omega
  have hb : 1 + b = d.2 := by dsimp [b]; omega
  have hDisp : d = (1 + a, 1 + b) := by
    apply Prod.ext
    · dsimp [k]
      exact ha.symm
    · exact hb.symm
  let p' : LPPDifferentiability.Path u (1 + a, 1 + b) :=
    hDisp ▸ (hStart ▸ p)
  have hp : pathWeight ω p' = lastPassage ω u (1 + a, 1 + b) := by
    calc
      pathWeight ω p' = pathWeight ω (hStart ▸ p) :=
        pathCast_weight ω hDisp (hStart ▸ p)
      _ = pathWeight ω p := by cases hStart; rfl
      _ = lastPassage ω (π 0) d := hMax
      _ = lastPassage ω u (1 + a, 1 + b) := by rw [hStart, hDisp]
  have hTraceFirst : p.vertex ⟨1, by omega⟩ = π 1 := by
    have h := hTrace ⟨1, by omega⟩
    simpa using h
  have hFirst : p'.vertex ⟨1, by omega⟩ = π 1 := by
    have hCast :
        Fin.cast (congrArg Nat.succ
          (congrArg (fun z : ℕ × ℕ => z.1 + z.2) hDisp))
          (⟨1, by rw [hLength]; omega⟩ : Fin (d.1 + d.2 + 1)) =
        (⟨1, by omega⟩ : Fin ((1 + a) + (1 + b) + 1)) := by
      apply Fin.ext
      rfl
    have hTransport := transportedPath_firstVertex hDisp
      (by rw [hLength]; omega) (hStart ▸ p)
    rw [hCast] at hTransport
    have hTraceFirstStart :
        (hStart ▸ p).vertex ⟨1, by omega⟩ = π 1 := by
      cases hStart
      exact hTraceFirst
    exact hTransport.trans hTraceFirstStart
  have hUniqueRoot := hUnique u (1 + a, 1 + b)
  have hkPos : 0 < k := by dsimp [k]; exact hd₁pos
  have hkLt : k < m := by dsimp [k]; omega
  have hkCoord : k = ((π m).1 - u.1 : ℤ).toNat := by
    dsimp [k]
    simpa using congrArg Int.toNat hd₁
  have hEastPass := passageTo_competitionTarget_east ω u m k hkPos
  have hNorthPass := passageTo_competitionTarget_north ω u m k hkLt
  have hkSub : k - 1 = a := by dsimp [a]
  have hmSub : m - k = 1 + b := by
    dsimp [k, b]
    omega
  have hmSub' : m - k - 1 = b := by
    dsimp [k, b]
    omega
  refine ⟨k, hkCoord, hkPos, hkLt, ?_, ?_⟩
  · intro hNorth
    have hFirstNorth : p'.vertex ⟨1, by omega⟩ = u + e₂ := hFirst.trans hNorth
    have hNorthStrict := north_first_forces_strict_child_passage ω u a b p' hp
      hUniqueRoot hFirstNorth
    have hE : lastPassage ω (u + e₁) (a, 1 + b) =
        passageTo ω (u + e₁) (competitionTarget u m k) := by
      rw [hEastPass, hkSub, hmSub]
    have hN : lastPassage ω (u + e₂) (1 + a, b) =
        passageTo ω (u + e₂) (competitionTarget u m k) := by
      rw [hNorthPass, hmSub', ha.symm]
    rw [← hE, ← hN]
    exact hNorthStrict.le
  · intro hEast
    have hFirstEast : p'.vertex ⟨1, by omega⟩ = u + e₁ := hFirst.trans hEast
    have hEastStrict := east_first_forces_strict_child_passage ω u a b p' hp
      hUniqueRoot hFirstEast
    have hE : lastPassage ω (u + e₁) (a, 1 + b) =
        passageTo ω (u + e₁) (competitionTarget u m k) := by
      rw [hEastPass, hkSub, hmSub]
    have hN : lastPassage ω (u + e₂) (1 + a, b) =
        passageTo ω (u + e₂) (competitionTarget u m k) := by
      rw [hNorthPass, hmSub', ha.symm]
    rw [← hE, ← hN]
    exact hEastStrict

private theorem cutIndex_eventually_ge_of_north_ray
    (ω : WeightEnvironment) (u : Lattice) (π : ℕ → Lattice)
    (hGeo : GeodesicGeometry.IsSemiInfiniteGeodesic ω u π)
    (hUnique : ∀ (v : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : LPPDifferentiability.Path v d => pathWeight ω p))
    (hfirst : π 1 = u + e₂)
    (hEscape : Tendsto (fun n => (π n).1) atTop atTop ∧
      Tendsto (fun n => (π n).2) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      (((π (n + 1)).1 - u.1 : ℤ).toNat) ≤ competitionCutIndex ω u n := by
  filter_upwards [hEscape.1.eventually_ge_atTop (u.1 + 1),
    hEscape.2.eventually_ge_atTop (u.2 + 1)] with n hn₁ hn₂
  let m := n + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmono : π n ≤ π m := by
    apply hGeo.2.1.monotone
    dsimp [m]
    omega
  have hInterior : u.1 < (π m).1 ∧ u.2 < (π m).2 := by
    exact ⟨lt_of_lt_of_le (by omega) hmono.1,
      lt_of_lt_of_le (by omega) hmono.2⟩
  obtain ⟨k, hcoord, hk, hkm, hNorthColor, _hEastColor⟩ :=
    ray_prefix_color_comparisons ω u m π hm hGeo hUnique hInterior
  have hcolor := hNorthColor hfirst
  have hcut := competitionCutIndex_ge_of_north_comparison ω u n k (by omega) hcolor
  simpa [m, hcoord] using hcut

private theorem cutIndex_eventually_lt_of_east_ray
    (ω : WeightEnvironment) (u : Lattice) (π : ℕ → Lattice)
    (hGeo : GeodesicGeometry.IsSemiInfiniteGeodesic ω u π)
    (hUnique : ∀ (v : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : LPPDifferentiability.Path v d => pathWeight ω p))
    (hfirst : π 1 = u + e₁)
    (hEscape : Tendsto (fun n => (π n).1) atTop atTop ∧
      Tendsto (fun n => (π n).2) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      competitionCutIndex ω u n < (((π (n + 1)).1 - u.1 : ℤ).toNat) := by
  filter_upwards [hEscape.1.eventually_ge_atTop (u.1 + 1),
    hEscape.2.eventually_ge_atTop (u.2 + 1)] with n hn₁ hn₂
  let m := n + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmono : π n ≤ π m := by
    apply hGeo.2.1.monotone
    dsimp [m]
    omega
  have hInterior : u.1 < (π m).1 ∧ u.2 < (π m).2 := by
    exact ⟨lt_of_lt_of_le (by omega) hmono.1,
      lt_of_lt_of_le (by omega) hmono.2⟩
  obtain ⟨k, hcoord, hk, hkm, _hNorthColor, hEastColor⟩ :=
    ray_prefix_color_comparisons ω u m π hm hGeo hUnique hInterior
  have hcolor := hEastColor hfirst
  have hcut := competitionCutIndex_lt_of_east_comparison ω u m k hk hkm hcolor
  simpa [m, hcoord] using hcut

private theorem face_directed_ray_ratio_eventually_between
    (u : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = u) (hRay : IsUpRightRay π)
    (g : DifferentiableShape) (ξ : Direction)
    (left right : Direction → Direction)
    (hFaceInterval : ∀ ξ η : Direction,
      η ∈ gFace g ξ ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (hDirected : IsFaceDirectedRay g ξ π)
    (a b : ℝ) (ha : a < (left ξ).val.1) (hb : (right ξ).val.1 < b) :
    ∀ᶠ n : ℕ in atTop,
      a < (((((π (n + 1)).1 - u.1 : ℤ).toNat : ℝ) /
        ((n + 1 : ℕ) : ℝ))) ∧
      (((((π (n + 1)).1 - u.1 : ℤ).toNat : ℝ) /
        ((n + 1 : ℕ) : ℝ))) < b := by
  change GeodesicGeometry.IsDirectedInto π (Subtype.val '' gFace g ξ) at hDirected
  have hBounds := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u π hStart hRay (gFace g ξ) (left ξ) (right ξ)
    (fun η hη => by
      have h := (hFaceInterval ξ η).mp hη
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) hDirected
  let ratio : ℕ → ℝ := fun n =>
    (((π n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)
  have hOrdinary := LPP.Busemann.ordinary_ray_normalized_cluster_bounds
    u π hStart hRay
  have hBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) ratio :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => (hOrdinary.1 n).1)
  have hAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) ratio :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => (hOrdinary.1 n).2)
  have hLower := eventually_lt_of_lt_liminf (ha.trans_le hBounds.1) hBelow
  have hUpper := eventually_lt_of_limsup_lt (hBounds.2.trans_lt hb) hAbove
  have hLowerShift := (Filter.tendsto_add_atTop_nat 1).eventually hLower
  have hUpperShift := (Filter.tendsto_add_atTop_nat 1).eventually hUpper
  filter_upwards [hLowerShift, hUpperShift] with n hnLower hnUpper
  have hdisp := ray_horizontal_displacement_bound u π hStart hRay n
  have hcast : (((π (n + 1)).1 - u.1 : ℤ).toNat : ℝ) =
      (((π (n + 1)).1 - u.1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hdisp.1
  constructor
  · rw [hcast]
    exact hnLower
  · rw [hcast]
    exact hnUpper

private theorem singleton_face_endpoints (g : DifferentiableShape) (c : Direction)
    (left right : Direction → Direction)
    (hFaceInterval : ∀ ξ η : Direction, η ∈ gFace g ξ ↔
      (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (hFace : 𝒰[g, c] = {c}) : left c = c ∧ right c = c := by
  have hCenter := (hFaceInterval c c).mp (by
    change shapeGradient g c = shapeGradient g c
    rfl)
  have hLeftMem : left c ∈ gFace g c :=
    (hFaceInterval c (left c)).mpr
      ⟨le_rfl, hCenter.1.trans hCenter.2⟩
  have hRightMem : right c ∈ gFace g c :=
    (hFaceInterval c (right c)).mpr
      ⟨hCenter.1.trans hCenter.2, le_rfl⟩
  have hLeftEq : left c = c := by
    change left c ∈ 𝒰[g, c] at hLeftMem
    rw [hFace] at hLeftMem
    exact Set.mem_singleton_iff.mp hLeftMem
  have hRightEq : right c = c := by
    change right c ∈ 𝒰[g, c] at hRightMem
    rw [hFace] at hRightMem
    exact Set.mem_singleton_iff.mp hRightMem
  exact ⟨hLeftEq, hRightEq⟩

private theorem interface_limit_and_direction (ω : WeightEnvironment) (y : Lattice)
    (c : Direction) (hFirst : Tendsto (fun n => (normalizedCompetitionInterface ω y n).1)
      atTop (𝓝 (c.val.1 : ℝ))) :
    Tendsto (normalizedCompetitionInterface ω y) atTop (𝓝 (quadrantInclusion c.val)) ∧
      competitionDirection ω y = c := by
  classical
  -- The exact root-level error supplies the second-coordinate limit.
  have hVector : Tendsto (normalizedCompetitionInterface ω y) atTop
      (𝓝 (quadrantInclusion c.val)) := by
    have hSecond : 1 - (c.val.1 : ℝ) = (c.val.2 : ℝ) := by
      linarith only [c.property.2.2]
    simpa only [hSecond, quadrantInclusion] using
      normalizedCompetitionInterface_tendsto_of_fst ω y (c.val.1 : ℝ) hFirst
  -- Uniqueness of limits identifies the defaulted definition with this direction.
  have hExists : ∃ ξ : Direction,
      Tendsto (normalizedCompetitionInterface ω y) atTop
        (𝓝 (quadrantInclusion ξ.val)) := ⟨c, hVector⟩
  have hDirection : competitionDirection ω y = c := by
    unfold competitionDirection
    rw [dite_eq_left hExists]
    have hLimit := tendsto_nhds_unique (Classical.choose_spec hExists) hVector
    apply Subtype.ext
    simpa only [toQuadrant_quadrantInclusion] using congrArg toQuadrant hLimit
  exact ⟨hVector, hDirection⟩

/-- Remark 4.4: finite interface cuts converge to the characterized threshold direction. -/
theorem exists_competition_interface_limit_event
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
      Tendsto (normalizedCompetitionInterface ω y) atTop (𝓝 (quadrantInclusion c.val)) ∧
      competitionDirection ω y = c := by
  classical
  have hMoment : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- Intersect selected-ray geometry with finite uniqueness.
  obtain ⟨Eselected, hSelectedMeas, hSelectedFull, _hSelectedShift,
    hSelectedSubset, hSelectedGeometry⟩ :=
    exists_selected_ray_geometry_event μ hμ hMoment g hShape P
  let uniqueSet : Set WeightEnvironment := {ω | ∀ (v : Lattice) (d : ℕ × ℕ),
    Function.Injective (fun p : LPPDifferentiability.Path v d => pathWeight ω p)}
  have hUniqueAE := Proof.finite_geodesics_unique_of_no_atoms μ
  have hUniqueFull : ∀ᵐ ω ∂weightLaw μ, ω ∈ uniqueSet := by
    filter_upwards [hUniqueAE] with ω hω
    intro v d
    exact (hω v d).1
  let A : Set WeightEnvironment := Eselected ∩ uniqueSet
  have hSelectedAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Eselected :=
    (mem_ae_iff_prob_eq_one hSelectedMeas).2 hSelectedFull
  have hAAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ A := by
    filter_upwards [hSelectedAE, hUniqueFull] with ω hsel hunique
    exact ⟨hsel, hunique⟩
  -- Take a measurable full subset of the common event.
  obtain ⟨E, hEMeas, hEFull, _hEShift, hESubset⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ A hAAE
  refine ⟨E, hEMeas, by simpa only [weightLaw] using hEFull, ?_, ?_⟩
  · intro ω hω
    exact hSelectedSubset (hESubset hω).1
  · intro ω hω y c hFace hBranchLow hBranchHigh _hMinus _hPlus
    have hωA := hESubset hω
    have hωSelected := hωA.1
    have hUniqueω : ∀ (v : Lattice) (d : ℕ × ℕ),
        Function.Injective (fun p : LPPDifferentiability.Path v d => pathWeight ω p) :=
      hωA.2
    have hPω : ω ∈ P.event := hSelectedSubset hωSelected
    -- The paper brackets each cut with selected rays at neighboring dense directions.
    obtain ⟨left, right, hFaceGeometry, _, _⟩ :=
      Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
    have hFaceInterval (ξ η : Direction) : η ∈ gFace g ξ ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
      rw [(hFaceGeometry ξ).2.1]
      rfl
    obtain ⟨hLeftEq, hRightEq⟩ := singleton_face_endpoints g c left right hFaceInterval hFace
    let hL : Direction → SupportTilt g.val :=
      fun ξ => GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ false
    let hR : Direction → SupportTilt g.val :=
      fun ξ => GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ true
    have hExtreme : ∀ ξ : Direction, SupportsAt g.val ξ (hL ξ).val ∧ SupportsAt g.val ξ (hR ξ).val ∧
          ∀ h : SupportTilt g.val, SupportsAt g.val ξ h.val →
            (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1 := by
      intro ξ
      simpa only [hL, hR] using GeodesicGeometry.oneSidedSupportTilt_supports_and_extreme
          μ g.val hShape ξ
    have hFaceLeft (ξ : Direction) : 𝒰[g, ξ] = supportFace g.val (hL ξ) :=
      Proof.gFace_eq_supportFace μ g hShape ξ (hL ξ) (hExtreme ξ).1
    have hFaceRight (ξ : Direction) : 𝒰[g, ξ] = supportFace g.val (hR ξ) :=
      Proof.gFace_eq_supportFace μ g hShape ξ (hR ξ) (hExtreme ξ).2.1
    have hSupportInterval (ξ η : Direction) : η ∈ supportFacesUnion g.val (hL ξ) (hR ξ) ↔
          (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
      rw [supportFacesUnion, ← hFaceLeft ξ, ← hFaceRight ξ, Set.union_self]
      exact hFaceInterval ξ η
    have hRate := GeodesicGeometry.expected_rate_shape_of_shape_function μ hMoment g.val hShape
    obtain ⟨hgcont, hhom, hconc⟩ :=
      LPPDifferentiability.expected_rate_shape_geometry_of_absolute_moment μ g.val hMoment hRate
    have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Direction
    obtain ⟨iLeft, hLeftSide, hLeftDirections⟩ :=
      GeodesicGeometry.exists_dense_directions_from_left q hq c
    obtain ⟨iRight, hRightSide, hRightDirections⟩ :=
      GeodesicGeometry.exists_dense_directions_from_right q hq c
    let ζ : ℕ → Direction := fun j => q (iLeft j)
    let η : ℕ → Direction := fun j => q (iRight j)
    have hLeftEndpointTendsto := LPP.Busemann.tendsto_leftEndpoint_of_tendsto_from_left
        g.val hgcont hconc hhom hL hR left right hExtreme hSupportInterval
        c ζ hLeftDirections (fun j => (hLeftSide j).le)
    have hRightEndpointTendsto := LPP.Busemann.tendsto_rightEndpoint_of_tendsto_from_right
        g.val hgcont hconc hhom hL hR left right hExtreme hSupportInterval
        c η hRightDirections (fun j => (hRightSide j).le)
    have hCoord : Continuous fun ξ : Direction => (ξ.val.1 : ℝ) := by fun_prop
    have hLeftCoordinateTendsto : Tendsto (fun j => ((left (ζ j)).val.1 : ℝ)) atTop
          (𝓝 (c.val.1 : ℝ)) := by
      have h := (hCoord.tendsto (left c)).comp hLeftEndpointTendsto
      simpa only [Function.comp_def, hLeftEq] using h
    have hRightCoordinateTendsto :
        Tendsto (fun j => ((right (η j)).val.1 : ℝ)) atTop
          (𝓝 (c.val.1 : ℝ)) := by
      have h := (hCoord.tendsto (right c)).comp hRightEndpointTendsto
      simpa only [Function.comp_def, hRightEq] using h
    -- A low barrier puts a north-first ray to the left of every finite cut.
    have hLowBarrier (ξ : Direction) (hξ : (ξ.val.1 : ℝ) < (c.val.1 : ℝ))
        (a : ℝ) (ha : a < (left ξ).val.1) :
        ∃ r : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, r n ≤ competitionCutIndex ω y n) ∧ ∀ᶠ n : ℕ in atTop,
              a < (r n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      obtain ⟨⟨hGeo, hDirected⟩, _, _⟩ := hSelectedGeometry ω hωSelected ξ y
      let π := selectedCocycleGeodesic (branchField P ξ false ω) false y
      have hStart := hGeo.1
      have hRay := hGeo.2.1
      change IsFaceDirectedRay g ξ π at hDirected
      have hCocycles := P.cocycles_on_event ω hPω ξ
      have hNegative : P.minus ξ ω (y + e₁) (y + e₂) < 0 := by
        change branchField P ξ false ω (y + e₁) (y + e₂) < 0
        exact hBranchLow ξ false hξ
      have hFirst : π 1 = y + e₂ := by
        change GeodesicGeometry.signedCocyclePath (P.minus ξ ω) false y 1 = _
        exact signedCocyclePath_north_of_diagonal_nonpos (P.minus ξ ω) hCocycles.1 y
          hNegative.le
      have hEscape := faceDirectedRay_coordinates_tendsto μ hμ hMoment
        g hShape ξ y π hStart hRay hDirected
      have hCut := cutIndex_eventually_ge_of_north_ray ω y π
        hGeo hUniqueω hFirst hEscape
      have hRatio := face_directed_ray_ratio_eventually_between y π
        hStart hRay g ξ left right hFaceInterval hDirected a
        ((right ξ).val.1 + 1) ha (by linarith)
      let r : ℕ → ℕ := fun n => ((π (n + 1)).1 - y.1 : ℤ).toNat
      have hRatioLower : ∀ᶠ n : ℕ in atTop,
          a < (r n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        filter_upwards [hRatio] with n hn
        exact hn.1
      exact ⟨r, by simpa only [r] using hCut, hRatioLower⟩
    -- A high barrier puts an east-first ray to the right of every finite cut.
    have hHighBarrier (ξ : Direction) (hξ : (c.val.1 : ℝ) < (ξ.val.1 : ℝ))
        (b : ℝ) (hb : (right ξ).val.1 < b) :
        ∃ s : ℕ → ℕ, (∀ n, s n ≤ n + 1) ∧ (∀ᶠ n : ℕ in atTop, competitionCutIndex ω y n < s n) ∧
            ∀ᶠ n : ℕ in atTop,
              (s n : ℝ) / ((n + 1 : ℕ) : ℝ) < b := by
      obtain ⟨_, ⟨hGeo, hDirected⟩, _⟩ := hSelectedGeometry ω hωSelected ξ y
      let π := selectedCocycleGeodesic (branchField P ξ true ω) true y
      have hStart := hGeo.1
      have hRay := hGeo.2.1
      change IsFaceDirectedRay g ξ π at hDirected
      have hCocycles := P.cocycles_on_event ω hPω ξ
      have hPositive : 0 < P.plus ξ ω (y + e₁) (y + e₂) := by
        change 0 < branchField P ξ true ω (y + e₁) (y + e₂)
        exact hBranchHigh ξ true hξ
      have hFirst : π 1 = y + e₁ := by
        change GeodesicGeometry.signedCocyclePath (P.plus ξ ω) true y 1 = _
        exact signedCocyclePath_east_of_diagonal_nonneg (P.plus ξ ω) hCocycles.2.2.1 y
          hPositive.le
      have hEscape := faceDirectedRay_coordinates_tendsto μ hμ hMoment
        g hShape ξ y π hStart hRay hDirected
      have hCut := cutIndex_eventually_lt_of_east_ray ω y π
        hGeo hUniqueω hFirst hEscape
      have hRatio := face_directed_ray_ratio_eventually_between y π
        hStart hRay g ξ left right hFaceInterval hDirected
        ((left ξ).val.1 - 1) b (by linarith) hb
      let s : ℕ → ℕ := fun n => ((π (n + 1)).1 - y.1 : ℤ).toNat
      have hsBound (n : ℕ) : s n ≤ n + 1 := by
        have hdisp := ray_horizontal_displacement_bound y π hStart hRay n
        have hcast : (s n : ℤ) = (π (n + 1)).1 - y.1 :=
          Int.toNat_of_nonneg hdisp.1
        exact_mod_cast (hcast ▸ hdisp.2)
      have hRatioUpper : ∀ᶠ n : ℕ in atTop,
          (s n : ℝ) / ((n + 1 : ℕ) : ℝ) < b := by
        filter_upwards [hRatio] with n hn
        exact hn.2
      exact ⟨s, hsBound, by simpa only [s] using hCut, hRatioUpper⟩
    -- Endpoint continuity lets these fixed barriers approach the singleton face.
    have hLower : ∀ a < (c.val.1 : ℝ), ∃ r : ℕ → ℕ,
        (∀ᶠ n : ℕ in atTop, r n ≤ competitionCutIndex ω y n) ∧
          ∀ᶠ n : ℕ in atTop,
            a < (r n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      intro a ha
      let a' := (a + (c.val.1 : ℝ)) / 2
      have ha' : a < a' := by dsimp [a']; linarith
      have ha'c : a' < (c.val.1 : ℝ) := by dsimp [a']; linarith
      obtain ⟨j, hj⟩ :=
        (hLeftCoordinateTendsto.eventually (Ioi_mem_nhds ha'c)).exists
      have hξ : ((ζ j).val.1 : ℝ) < (c.val.1 : ℝ) := by
        exact_mod_cast hLeftSide j
      obtain ⟨r, hCut, hRatio⟩ := hLowBarrier (ζ j) hξ a' hj
      exact ⟨r, hCut, hRatio.mono fun n hn => ha'.trans hn⟩
    have hUpper : ∀ (b : ℝ), (c.val.1 : ℝ) < b → ∃ s : ℕ → ℕ,
        (∀ n, s n ≤ n + 1) ∧
        (∀ᶠ n : ℕ in atTop, competitionCutIndex ω y n < s n) ∧
          ∀ᶠ n : ℕ in atTop,
            (s n : ℝ) / ((n + 1 : ℕ) : ℝ) < b := by
      intro b hb
      let b' := ((c.val.1 : ℝ) + b) / 2
      have hcb' : (c.val.1 : ℝ) < b' := by dsimp [b']; linarith
      have hb'b : b' < b := by dsimp [b']; linarith
      obtain ⟨j, hj⟩ :=
        (hRightCoordinateTendsto.eventually (Iio_mem_nhds hcb')).exists
      have hξ : (c.val.1 : ℝ) < ((η j).val.1 : ℝ) := by
        exact_mod_cast hRightSide j
      obtain ⟨s, hsBound, hCut, hRatio⟩ := hHighBarrier (η j) hξ b' hj
      exact ⟨s, hsBound, hCut, hRatio.mono fun n hn => hn.trans hb'b⟩
    have hFirst := normalized_interface_first_tendsto_of_cut_squeeze
      ω y (c.val.1 : ℝ) hLower hUpper
    exact interface_limit_and_direction ω y c hFirst

end LPP.NoThreeGeodesics
