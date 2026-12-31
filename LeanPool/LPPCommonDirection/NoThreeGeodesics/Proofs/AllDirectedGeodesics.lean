/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.BoundaryHits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessInputs
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.NoJacobianCharge
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RayPrefixes
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAlternative
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemann
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PrefixCalibrationLimit
import Mathlib.Tactic

/-!
# Busemann calibration for every directed geodesic

The vanishing Jacobian calibrates each selected geodesic by an extreme Busemann branch. Limits
of calibrated prefixes extend this conclusion to every face-directed geodesic. This supports
Theorem 4.1 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem upRightRay_nontrivial_of_coordinate_escape
    {π : ℕ → Lattice} (hRay : IsUpRightRay π)
    (hEast : Tendsto (fun n => (π n).1) atTop atTop)
    (hNorth : Tendsto (fun n => (π n).2) atTop atTop) :
    IsNontrivialRay π := by
  constructor
  · obtain ⟨n, _hAtLevel, hStep, _hAfter, _hBound⟩ :=
      LPPDifferentiability.up_right_path_last_east_departure
        π hRay hEast (π 0).1 le_rfl
    exact ⟨n, by simpa [latticeEast] using hStep⟩
  · obtain ⟨n, hn, _hAtLevel, hStep, _hBefore⟩ :=
      LPPDifferentiability.up_right_path_first_north_arrival
        π hRay hNorth ((π 0).2 + 1) (by omega)
    refine ⟨n - 1, ?_⟩
    have hIndex : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
    rw [hIndex]
    simpa [latticeNorth] using hStep

private theorem selected_ray_outer_calibration
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (ω : WeightEnvironment) (hω : ω ∈ Q.event)
    (hJacobian_zero : ∀ τ ∈ selectedGeodesicFamily ω, IsNontrivialRay τ →
      ∀ ξ : Direction, IsFaceDirected g ξ τ → ∀ z : Lattice,
        J[Q.minus ξ ω,geodesicBusemannVersion ω τ,Q.plus ξ ω] z = 0)
    (τ : ℕ → Lattice) (hSelected : τ ∈ selectedGeodesicFamily ω)
    (hNontrivial : IsNontrivialRay τ) :
    ∃ ξ : Direction, ∃ plusBranch : Bool,
      CalibratesRay ω (if plusBranch then Q.plus ξ ω else Q.minus ξ ω) τ := by
  -- The selected extension is an ordinary ray, with both coordinates escaping.
  obtain ⟨u, d, σ, hσ, hτeq⟩ := hSelected
  let πσ := eastFirstExtension σ ⟨ω, hσ⟩
  have hSelected : πσ ∈ selectedGeodesicFamily ω := ⟨u, d, σ, hσ, rfl⟩
  have hτeq : τ = πσ := hτeq
  have hRay : πσ ∈ 𝒢[ω,u] :=
    (Proof.eastFirstExtension_spec σ).2.2.1 ⟨ω, hσ⟩ |>.1
  have hNontrivial : IsNontrivialRay πσ := by simpa only [hτeq] using hNontrivial
  obtain ⟨ξ, hDirected⟩ := Q.nontrivial_directed ω hω u πσ hRay hNontrivial
  have hEscape := faceDirectedRay_coordinates_tendsto μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
    g hShape ξ u πσ hRay.1 hRay.2.1 hDirected
  -- The process event gives existence of A_π, which calibrates the selected ray.
  let ωA : GeodesicBusemannEnvironment μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos) :=
    ⟨ω, Q.busemann_event_subset hω⟩
  let πA : GeodesicBusemannRay ω :=
    ⟨πσ, ⟨by simpa only [← hRay.1] using hRay, hEscape⟩⟩
  have hA := (Proof.geodesicBusemann_characterization μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ωA πA).1
  have hVersion := Proof.geodesicBusemannVersion_eq μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ωA πA
  let Aπ : LatticeField := geodesicBusemannVersion ω πσ
  have hAπ : IsGeodesicBusemann ω πσ Aπ := by
    dsimp only [Aπ]
    rw [hVersion]
    exact hA
  -- Step 1 of Section 6.3: apply Corollary 5.3 to the process branches and A_π.
  have hSandwich := Q.sandwich_on_event ω hω ξ u πσ hRay hDirected
  have hCocycles := Q.cocycles_on_event ω hω ξ
  have hAlternative := Proof.geodesic_calibration_alternative ω
    (Q.minus ξ ω) Aπ (Q.plus ξ ω)
    hCocycles.1 hAπ.2.1 hCocycles.2.2.1
    hCocycles.2.1 hAπ.2.2.1 hCocycles.2.2.2
    hSandwich.1 hSandwich.2 (hJacobian_zero πσ hSelected hNontrivial ξ hDirected)
  rcases hAlternative.2 πσ hRay.2.1 hAπ.2.2.2 with hMinus | hPlus
  · exact ⟨ξ, false, by simpa only [hτeq, Bool.false_eq_true, ite_false] using hMinus⟩
  · exact ⟨ξ, true, by simpa only [hτeq, ite_true] using hPlus⟩

/-- *Geodesics with a common direction*, Theorem 4.1.

On one invariant event of full probability, every face-directed semi-infinite geodesic is
calibrated for its entire length by one of the two Busemann branches. The proof follows
Section 6.3. -/
theorem exists_invariant_busemann_geodesic_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ Ω₂ : Set WeightEnvironment, ∃ h₂ : Ω₂ ⊆ P.event,
      MeasurableSet Ω₂ ∧ weightLaw μ Ω₂ = 1 ∧
      (∀ (z : Lattice) (ω : WeightEnvironment),
        shiftEnvironment z ω ∈ Ω₂ ↔ ω ∈ Ω₂) ∧
      ∀ (ω : WeightEnvironment) (hω : ω ∈ Ω₂),
        ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
          π ∈ 𝒢[ω,u] → IsFaceDirected g ξ π →
            IsBusemannGeodesic ω
                (busemannCocycle P ⟨ω, h₂ hω⟩ ξ false) u π ∨
              IsBusemannGeodesic ω
                (busemannCocycle P ⟨ω, h₂ hω⟩ ξ true) u π := by
  classical
  let hAbs : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- Intersect the process event with the event where the Jacobian vanishes.
  obtain ⟨Q, hQminus, hQplus, hQevent⟩ :=
    Proof.exists_geodesic_busemann_process μ hμ hneg hpos g hShape P
  -- Apply the Jacobian-zero theorem with a fixed countable dense set of directions.
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Direction
  let D : Set Direction := Set.range q
  have hDcount : D.Countable := Set.countable_range q
  have hDdense : Dense D := by
    change Dense (Set.range q)
    exact hq
  obtain ⟨Ω₁'', hCommonMeasurable, hCommonFull, hCommonSign, _hCommonApi, hJacobian_zeroQ⟩ :=
    exists_no_jacobian_charge_event_for_process μ hμ hneg hpos g hShape Q
      D hDcount hDdense
  -- Section 6.3: intersect the Jacobian-zero event over all lattice shifts.
  have hCommonAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Ω₁'' :=
    (mem_ae_iff_prob_eq_one hCommonMeasurable).mpr hCommonFull
  obtain ⟨Ω₂, hΩMeas, hΩFull, hΩShift, hΩSubset⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ Ω₁'' hCommonAE
  have h₂ : Ω₂ ⊆ P.event := by
    intro ω hω
    exact hQevent (hCommonSign (hΩSubset hω)).1
  refine ⟨Ω₂, h₂, hΩMeas, by simpa only [weightLaw] using hΩFull, ?_, ?_⟩
  · intro z ω
    constructor
    · intro hω
      have hBack := hΩShift (-z) (shiftEnvironment z ω) hω
      simpa [shiftEnvironment, LPPDifferentiability.environmentTranslationEquiv]
        using hBack
    · exact hΩShift z ω
  · intro ω hω ξ u π hπ hDirected
    have hCore := hΩSubset hω
    have hωQ : ω ∈ Q.event := (hCommonSign hCore).1
    change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
    rcases hπ with ⟨hStart, hRay, _hSegments⟩
    -- Step 2 of Section 6.3: coordinate escape gives a prefix with both step types.
    have hEscape := faceDirectedRay_coordinates_tendsto μ hμ hAbs
      g hShape ξ u π hStart hRay hDirected
    have hπGeo : π ∈ 𝒢[ω,u] := ⟨hStart, hRay, _hSegments⟩
    have hNontrivial := upRightRay_nontrivial_of_coordinate_escape hRay
      hEscape.1 hEscape.2
    rcases hNontrivial with ⟨⟨kEast, hEast⟩, ⟨kNorth, hNorth⟩⟩
    let m₀ : ℕ := max kEast kNorth + 1
    have hEastPrefix : ∃ k < m₀, π (k + 1) = π k + e₁ := by
      exact ⟨kEast, by dsimp [m₀]; omega, hEast⟩
    have hNorthPrefix : ∃ k < m₀, π (k + 1) = π k + e₂ := by
      exact ⟨kNorth, by dsimp [m₀]; omega, hNorth⟩
    -- `eq:Pm`: extend the actual `rayPrefix` by `selectedPrefixExtension`.
    have hPrefixChoice (m : ℕ) (hm : m₀ ≤ m) :
        ∃ p : Direction × Bool, ∀ k < m,
          (if p.2 then Q.plus p.1 ω else Q.minus p.1 ω)
            (π k) (π (k + 1)) = ω (π k) := by
      let πσ := selectedPrefixExtension π hπGeo m
      have hτSelected := selectedPrefixExtension_mem π hπGeo m
      have hMatches : ∀ k ≤ m, πσ k = π k :=
        selectedPrefixExtension_eq_on_prefix π hπGeo m
      have hτNontrivial : IsNontrivialRay πσ := by
        constructor
        · rcases hEastPrefix with ⟨k, hk, hStep⟩
          refine ⟨k, ?_⟩
          rw [hMatches (k + 1) (by omega), hMatches k (by omega)]
          exact hStep
        · rcases hNorthPrefix with ⟨k, hk, hStep⟩
          refine ⟨k, ?_⟩
          rw [hMatches (k + 1) (by omega), hMatches k (by omega)]
          exact hStep
      obtain ⟨ξm, plusBranch, hCalQ⟩ := selected_ray_outer_calibration
        μ hμ hneg hpos g hShape Q ω hωQ (hJacobian_zeroQ ω hCore) πσ hτSelected hτNontrivial
      refine ⟨(ξm, plusBranch), ?_⟩
      intro k hk
      have hCal := hCalQ k
      rw [hMatches k (Nat.le_of_lt hk), hMatches (k + 1) (by omega)] at hCal
      exact hCal
    let parameters : ∀ m, m₀ ≤ m → Direction × Bool := fun m hm =>
      Classical.choose (hPrefixChoice m hm)
    let ξseq : ℕ → Direction := fun m =>
      if hm : m₀ ≤ m then (parameters m hm).1 else ξ
    let plusBranchSequence : ℕ → Bool := fun m =>
      if hm : m₀ ≤ m then (parameters m hm).2 else false
    have hPrefixCalibration : ∀ m, m₀ ≤ m → ∀ k < m,
        (if plusBranchSequence m then Q.plus (ξseq m) ω else Q.minus (ξseq m) ω)
          (π k) (π (k + 1)) = ω (π k) := by
      intro m hm k hk
      have h := (Classical.choose_spec (hPrefixChoice m hm)) k hk
      simpa [ξseq, plusBranchSequence, parameters, hm] using h
    -- The prefix-limit lemma passes these calibrations to one limiting branch and face.
    obtain ⟨ξlim, plusBranchLimit, hCalLim, _hDirectedLim, hFaceEq⟩ :=
      exists_branch_calibration_limit_of_prefixes hμ hAbs hShape Q ω hωQ
        u π hπGeo ξ hDirected m₀
        hEastPrefix hNorthPrefix ξseq plusBranchSequence hPrefixCalibration
    have hLimInOwnFace : ξlim ∈ gFace g ξlim := by
      change shapeGradient g ξlim = shapeGradient g ξlim
      rfl
    have hLimInFace : ξlim ∈ gFace g ξ := by
      rw [← hFaceEq]
      exact hLimInOwnFace
    have hFaceConst := Q.constant_on_face ω hωQ ξ ξlim hLimInFace
    have hCalAtξ :
        CalibratesRay ω (if plusBranchLimit then Q.plus ξ ω else Q.minus ξ ω) π := by
      cases plusBranchLimit
      · intro n
        rw [hFaceConst.1]
        exact hCalLim n
      · intro n
        rw [hFaceConst.2]
        exact hCalLim n
    have hQMinusP : Q.minus ξ ω = P.minus ξ ω := by
      simpa only using congrArg (fun R => R ξ ω) hQminus
    have hQPlusP : Q.plus ξ ω = P.plus ξ ω := by
      simpa only using congrArg (fun R => R ξ ω) hQplus
    have hCalP :
        CalibratesRay ω (if plusBranchLimit then P.plus ξ ω else P.minus ξ ω) π := by
      cases plusBranchLimit
      · intro n
        rw [← hQMinusP]
        exact hCalAtξ n
      · intro n
        rw [← hQPlusP]
        exact hCalAtξ n
    cases plusBranchLimit with
    | false =>
        have hCocycleCalibration :
            CalibratesRay ω
              (busemannCocycle P ⟨ω, h₂ hω⟩ ξ false).val π := by
          simpa [busemannCocycle] using hCalP
        exact Or.inl ⟨hStart, hRay, hCocycleCalibration⟩
    | true =>
        have hCocycleCalibration :
            CalibratesRay ω
              (busemannCocycle P ⟨ω, h₂ hω⟩ ξ true).val π := by
          simpa [busemannCocycle] using hCalP
        exact Or.inr ⟨hStart, hRay, hCocycleCalibration⟩

end LPP.NoThreeGeodesics
