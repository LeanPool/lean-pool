/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessDirectionIdentities
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessDirectionalLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessAxisLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.OrdinaryRayFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.OrdinaryRayExtrema
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannSandwich
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents

/-!
# A common event for the Busemann process

One invariant event of probability one carries the cocycle, order, limit, calibration, and
extremal-geodesic assertions of Theorem 3.5. Restricting this event retains the same branch
fields for the arguments in Section 6 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
Theorem 3.5: one process satisfies all eight assertions on a common measurable invariant event
of probability one.
-/
theorem Proof.exists_busemann_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    let hAbs : HasAbsoluteMomentAbove μ 2 :=
      has_absolute_moment_above_two_of_part_moments μ hneg hpos
    ∃ (P : DirectionIndexedBusemannProcess μ g)
      (left right : Direction → Direction)
      (intoA : P.event ⊆ geodesicBusemannEvent μ hμ hAbs),
      -- `eq:face-ends`: the endpoints used in the continuity clauses.
      (∀ ξ : Direction,
        𝒰[g, ξ] =
          {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1) ∧
      -- Theorem 3.5(a).
      (∀ ω ∈ P.event, ∀ (ξ : Direction) (plus : Bool),
        isAdditive (busemannBranch P ξ plus ω) ∧
          recoversEnvironment ω (busemannBranch P ξ plus ω) ∧
          ∀ x y z : Lattice,
            busemannBranch P ξ plus ω (x + z) (y + z) =
              busemannBranch P ξ plus (shiftEnvironment z ω) x y) ∧
      -- Theorem 3.5(b), `t.mono`.
      (∀ ω ∈ P.event, ∀ ξ ζ : Direction, ξ.val.1 < ζ.val.1 →
        cocycleSoutheastLE (B⁻[P, ξ] ω) (B⁺[P, ξ] ω) ∧
          cocycleSoutheastLE (B⁺[P, ξ] ω) (B⁻[P, ζ] ω) ∧
          cocycleSoutheastLE (B⁻[P, ζ] ω) (B⁺[P, ζ] ω)) ∧
      -- Theorem 3.5(b), `eq:face-const`.
      (∀ ω ∈ P.event, ∀ ξ ζ : Direction,
        ξ.val.1 < ζ.val.1 → ζ ∈ 𝒰[g, ξ] →
        B⁻[P, ξ] ω = B⁺[P, ξ] ω ∧
          B⁺[P, ξ] ω = B⁻[P, ζ] ω ∧
          B⁻[P, ζ] ω = B⁺[P, ζ] ω) ∧
      (∀ ω ∈ P.event, ∀ ξ : Direction,
        𝒰[g, ξ] ≠ {ξ} → B⁻[P, ξ] ω = B⁺[P, ξ] ω) ∧
      -- Theorem 3.5(c), `eq:bus-cont`: both approaching branches.
      (∀ ω ∈ P.event, ∀ (ξ : Direction) (plus : Bool) (x y : Lattice),
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x y)
          (nhdsWithin (right ξ)
            {ζ : Direction | (right ξ).val.1 < ζ.val.1})
          (𝓝 (B⁺[P, right ξ] ω x y)) ∧
        B⁺[P, right ξ] ω x y = B⁺[P, ξ] ω x y ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x y)
          (nhdsWithin (left ξ)
            {ζ : Direction | ζ.val.1 < (left ξ).val.1})
          (𝓝 (B⁻[P, left ξ] ω x y)) ∧
        B⁻[P, left ξ] ω x y = B⁻[P, ξ] ω x y) ∧
      -- Theorem 3.5(d), `eq:axes`.
      (∀ ω ∈ P.event, ∀ (x : Lattice) (plus : Bool),
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₁))
          (approachDirection (1, 0)) (𝓝 (ω x)) ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₂))
          (approachDirection (1, 0)) atTop ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₂))
          (approachDirection (0, 1)) (𝓝 (ω x)) ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₁))
          (approachDirection (0, 1)) atTop) ∧
      -- Theorem 3.5(e): all ordinary nontrivial rays.
      (∀ ω ∈ P.event, ∀ (u : Lattice) (π : ℕ → Lattice),
        π ∈ 𝒢[ω,u] → ¬ IsTrivialRay u π →
        ∃ ξ : Direction, IsFaceDirectedRay g ξ π) ∧
      -- Theorem 3.5(f): every calibrated ray, with unrestricted ties.
      (∀ (ω : WeightEnvironment) (hω : ω ∈ P.event),
        ∀ (ξ : Direction) (plus : Bool) (u : Lattice) (π : ℕ → Lattice),
          IsBusemannGeodesic ω
            (recoveringBusemannBranch P ξ plus ⟨ω, hω⟩) u π →
          IsFaceDirectedRay g ξ π) ∧
      -- Theorem 3.5(g), `eq:Api`, `eq:sandwich`.
      (∀ (ω : WeightEnvironment) (hω : ω ∈ P.event),
        ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
          π ∈ 𝒢[ω,u] → IsFaceDirectedRay g ξ π →
          ∃ hπA : π ∈ geodesicBusemannDomain ω,
            let ωA : GeodesicBusemannEnvironment μ hμ hAbs :=
              ⟨ω, intoA hω⟩
            let πA : GeodesicBusemannRay ω := ⟨π, hπA⟩
            IsGeodesicBusemann ω π A[ωA, πA] ∧
              cocycleSoutheastLE (B⁻[P, ξ] ω) A[ωA, πA] ∧
              cocycleSoutheastLE A[ωA, πA] (B⁺[P, ξ] ω) ∧
              (B⁻[P, ξ] ω = B⁺[P, ξ] ω →
                ∀ plus : Bool,
                  IsBusemannGeodesic ω
                    (recoveringBusemannBranch P ξ plus ⟨ω, hω⟩) u π)) ∧
      -- Theorem 3.5(h), `eq:extremal`.
      (∀ ω ∈ P.event, ∀ (ξ : Direction) (u : Lattice),
        let γminus := selectedCocycleGeodesic (B⁻[P, ξ] ω) false u
        let γplus := selectedCocycleGeodesic (B⁺[P, ξ] ω) true u
        γminus ∈ 𝒢[ω,u] ∧ IsFaceDirectedRay g ξ γminus ∧
          γplus ∈ 𝒢[ω,u] ∧ IsFaceDirectedRay g ξ γplus ∧
          ∀ π : ℕ → Lattice,
            π ∈ 𝒢[ω,u] → IsFaceDirectedRay g ξ π →
            ∀ n : ℕ,
              (γminus n).1 ≤ (π n).1 ∧
                (π n).1 ≤ (γplus n).1) := by
  classical
  let hAbs := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- Choose one canonical process, then retain its fields through every refinement.
  obtain ⟨P₀⟩ := exists_direction_indexed_busemann_process μ hμ hAbs g hShape
  let P := P₀
  obtain ⟨N, hNM, hNF, hOrdinary⟩ :=
    exists_ordinary_ray_face_event μ hμ hAbs g hShape
  obtain ⟨G, hGM, hGF, _hGI, _hGP, hSelected⟩ :=
    exists_selected_ray_geometry_event μ hμ hAbs g hShape P
  obtain ⟨O, hOM, hOF, _hOI, hOP, hOrder, hConstant, hSigns⟩ :=
    exists_process_order_event μ hμ hAbs g hShape P
  obtain ⟨L, faceLeft, faceRight, hLM, hLF, _hLP, hFace, hLimits⟩ :=
    exists_process_directional_limits μ hμ hneg hpos g hShape P
  obtain ⟨X, hXM, hXF, _hXP, hAxes⟩ :=
    exists_process_axis_limit_event μ hμ hAbs g hShape P
  obtain ⟨A, _hAP, hAA, hAM, hAF, hSandwich⟩ :=
    exists_geodesic_busemann_sandwich_and_calibration μ hμ hneg hpos g hShape P
  obtain ⟨T, hTM, hTF, _hTP, hExtrema⟩ :=
    exists_ordinary_ray_extrema_event μ hμ hneg hpos g hShape P
  -- Take the invariant core of the intersection to obtain the common event.
  let S := O ∩ (L ∩ (X ∩ (A ∩ (T ∩ (N ∩ G)))))
  have hSAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ S := by
    filter_upwards [(mem_ae_iff_prob_eq_one hOM).2 hOF,
      (mem_ae_iff_prob_eq_one hLM).2 hLF,
      (mem_ae_iff_prob_eq_one hXM).2 hXF,
      (mem_ae_iff_prob_eq_one hAM).2 hAF,
      (mem_ae_iff_prob_eq_one hTM).2 hTF,
      (mem_ae_iff_prob_eq_one hNM).2 hNF,
      (mem_ae_iff_prob_eq_one hGM).2 hGF] with ω hO hL hX hA hT hN hG
    exact ⟨hO, hL, hX, hA, hT, hN, hG⟩
  obtain ⟨Ω₁, hCM, hCF, hCI, hCS⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ S hSAE
  have hCP : Ω₁ ⊆ P.event := fun _ hω => hOP (hCS hω).1
  let R : DirectionIndexedBusemannProcess μ g :=
    { P with
      event := Ω₁
      measurable_event := hCM
      full_event := hCF
      invariant_event := by
        intro z ω
        constructor
        · intro hω
          have hBack := hCI (-z) (shiftEnvironment z ω) hω
          have hEq : shiftEnvironment (-z) (shiftEnvironment z ω) = ω := by
            funext u
            simp
          exact hEq ▸ hBack
        · exact hCI z ω
      canonical_on_event := fun ω hω => P.canonical_on_event ω (hCP hω)
      cocycles_on_event := fun ω hω => P.cocycles_on_event ω (hCP hω)
      covariance_on_event := fun ω hω => P.covariance_on_event ω (hCP hω) }
  have intoA : R.event ⊆ geodesicBusemannEvent μ hμ hAbs :=
    fun _ hω => hAA (hCS hω).2.2.2.1
  refine ⟨R, faceLeft, faceRight, intoA, hFace, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω ξ plusBranch
    -- The process identities give additivity, recovery, and spatial covariance.
    have hCocycle := P.cocycles_on_event ω (hCP hω) ξ
    have hCov := P.covariance_on_event ω (hCP hω) ξ
    cases plusBranch with
    | false => exact ⟨hCocycle.1, hCocycle.2.1, fun x y z => (hCov x y z).1⟩
    | true => exact ⟨hCocycle.2.2.1, hCocycle.2.2.2, fun x y z => (hCov x y z).2⟩
  · intro ω hω ξ ζ hLt
    exact ⟨(hOrder ω (hCS hω).1 ξ).1,
      (hOrder ω (hCS hω).1 ξ).2 ζ hLt, (hOrder ω (hCS hω).1 ζ).1⟩
  · intro ω hω ξ ζ hLt hζ
    -- A strict pair in one face makes that face nondegenerate.
    have hNe : ζ ≠ ξ := fun h => (ne_of_gt hLt)
      (congrArg (fun η : Direction => η.val.1) h)
    have hBranches_eq := hSigns ω (hCS hω).1 ξ ⟨ζ, hNe, hζ⟩
    have hConst := hConstant ω (hCS hω).1 ξ ζ hζ
    exact ⟨hBranches_eq ξ rfl, hConst.2.trans (hBranches_eq ζ hζ).symm,
      hBranches_eq ζ hζ⟩
  · intro ω hω ξ hNondegenerate
    have hWitness : ∃ ζ : Direction, ζ ≠ ξ ∧ ζ ∈ 𝒰[g, ξ] := by
      by_contra h
      push Not at h
      apply hNondegenerate
      exact Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun ζ hζ => by
        by_contra hNe
        exact h ζ hNe hζ⟩
    exact hSigns ω (hCS hω).1 ξ hWitness ξ rfl
  · intro ω hω ξ plusBranch x y
    exact hLimits ω (hCS hω).2.1 ξ plusBranch x y
  · intro ω hω x plusBranch
    cases plusBranch with
    | false => exact hAxes ω (hCS hω).2.2.1 x false
    | true => exact hAxes ω (hCS hω).2.2.1 x true
  · intro ω hω u π hπ hNontrivial
    exact hOrdinary ω (hCS hω).2.2.2.2.2.1 u π hπ
      (nontrivial_ray_of_not_trivial hπ hNontrivial)
  · intro ω hω ξ plusBranch u π hπ
    -- Use the unrestricted calibrated-ray conclusion, including all ties.
    have hField : π ∈ fieldGeodesics ω (branchField P ξ plusBranch ω) u := by
      cases plusBranch <;> exact ⟨hπ.1, hπ.2.1, hπ.2.2⟩
    exact ((hSelected ω (hCS hω).2.2.2.2.2.2 ξ u).2.2 plusBranch π hField).2
  · intro ω hω ξ u π hπ hDirected
    -- Retain the ray and its Busemann function A_π when applying the branch bounds.
    obtain ⟨hDomain, _hVersion, hApi, hLower, hUpper, hCalibratesOfBranchesEq⟩ :=
      hSandwich ω (hCS hω).2.2.2.1 ξ u π hπ hDirected
    exact ⟨hDomain, hApi, hLower, hUpper, hCalibratesOfBranchesEq⟩
  · intro ω hω ξ u
    -- The same selected extrema bound every ordinary ray in the face.
    have h := hExtrema ω (hCS hω).2.2.2.2.1 ξ u
    exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2,
      fun π hπ hDirected n => h.2.2 π ⟨hπ, hDirected⟩ n⟩

/--
Theorem 3.5 and Section 6: restricting the process event gives the common measurable invariant
event needed for the marked-event argument, with the same branch fields.
-/
theorem Proof.exists_geodesic_busemann_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ Q : GeodesicBusemannProcess μ g hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos),
      Q.minus = P.minus ∧ Q.plus = P.plus ∧ Q.event ⊆ P.event := by
  classical
  let hAbs := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- Meet all process events before taking the invariant core.
  obtain ⟨O, hOM, hOF, _hOI, hOP, hOrder, hConstant, hSigns⟩ :=
    exists_process_order_event μ hμ hAbs g hShape P
  obtain ⟨L, faceLeft, faceRight, hLM, hLF, _hLP, hFace, hLimits⟩ :=
    exists_process_directional_limits μ hμ hneg hpos g hShape P
  obtain ⟨X, hXM, hXF, _hXP, hAxes⟩ :=
    exists_process_axis_limit_event μ hμ hAbs g hShape P
  obtain ⟨N, hNM, hNF, hOrdinary⟩ :=
    exists_ordinary_ray_face_event μ hμ hAbs g hShape
  obtain ⟨G, hGM, hGF, _hGI, _hGP, hSelected⟩ :=
    exists_selected_ray_geometry_event μ hμ hAbs g hShape P
  obtain ⟨A, _hAP, hAA, hAM, hAF, hSandwich⟩ :=
    exists_geodesic_busemann_sandwich_and_calibration μ hμ hneg hpos g hShape P
  let S := O ∩ (L ∩ (X ∩ (N ∩ (G ∩ A))))
  have hSAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ S := by
    filter_upwards [(mem_ae_iff_prob_eq_one hOM).2 hOF,
      (mem_ae_iff_prob_eq_one hLM).2 hLF,
      (mem_ae_iff_prob_eq_one hXM).2 hXF,
      (mem_ae_iff_prob_eq_one hNM).2 hNF,
      (mem_ae_iff_prob_eq_one hGM).2 hGF,
      (mem_ae_iff_prob_eq_one hAM).2 hAF] with ω hO hL hX hN hG hA
    exact ⟨hO, hL, hX, hN, hG, hA⟩
  obtain ⟨Ω₁, hCM, hCF, hCI, hCS⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ S hSAE
  have hCP : Ω₁ ⊆ P.event := fun _ hω => hOP (hCS hω).1
  -- Restrict the process event while keeping its branch fields fixed.
  let R : DirectionIndexedBusemannProcess μ g :=
    { P with
      event := Ω₁
      measurable_event := hCM
      full_event := hCF
      invariant_event := by
        intro z ω
        constructor
        · intro hω
          have hBack := hCI (-z) (shiftEnvironment z ω) hω
          have hEq : shiftEnvironment (-z) (shiftEnvironment z ω) = ω := by
            funext u
            simp
          exact hEq ▸ hBack
        · exact hCI z ω
      canonical_on_event := fun ω hω => P.canonical_on_event ω (hCP hω)
      cocycles_on_event := fun ω hω => P.cocycles_on_event ω (hCP hω)
      covariance_on_event := fun ω hω => P.covariance_on_event ω (hCP hω) }
  refine ⟨{ toDirectionIndexedBusemannProcess := R
            busemann_event_subset := fun _ hω => hAA (hCS hω).2.2.2.2.2
            ordered_on_event := fun ω hω => hOrder ω (hCS hω).1
            constant_on_face := fun ω hω => hConstant ω (hCS hω).1
            nontrivial_directed := fun ω hω => hOrdinary ω (hCS hω).2.2.2.1
            calibrated_directed := ?_
            sandwich_on_event := ?_
            left_limit_on_event := ?_
            right_limit_on_event := ?_
            axes_on_event := ?_ }, rfl, rfl, hCP⟩
  · intro ω hω ξ u π hπ hCalibrated
    -- Express calibration by the recovering cocycle as edge calibration by its lattice field.
    rcases hCalibrated with hMinus | hPlus
    · exact (hSelected ω (hCS hω).2.2.2.2.1 ξ u).2.2 false π
        ⟨hπ.1, hπ.2.1, hMinus⟩ |>.2
    · exact (hSelected ω (hCS hω).2.2.2.2.1 ξ u).2.2 true π
        ⟨hπ.1, hπ.2.1, hPlus⟩ |>.2
  · intro ω hω ξ u π hπ hDirected
    have h := hSandwich ω (hCS hω).2.2.2.2.2 ξ u π hπ hDirected
    obtain ⟨hDomain, hVersion, _hApi, hLower, hUpper, _hCalibrates⟩ := h
    rw [← hVersion] at hLower hUpper
    exact ⟨hLower, hUpper⟩
  · intro ω hω ξ x y plusBranch
    -- Inside a face the branch is constant; its left endpoint supplies the limit.
    have hL := hLimits ω (hCS hω).2.1 ξ plusBranch x y
    apply tendsto_left_of_face_endpoint _ (faceLeft ξ) ξ _ (hFace ξ).2.1
    · intro ζ hLower hUpper
      have hζ : ζ ∈ 𝒰[g, ξ] := by
        rw [(hFace ξ).1]
        exact ⟨hLower.le, hUpper.le.trans (hFace ξ).2.2⟩
      have hFields := hConstant ω (hCS hω).1 ξ ζ hζ
      cases plusBranch with
      | false => exact congrFun (congrFun hFields.1.symm x) y
      | true =>
          have hBranches_eq := hSigns ω (hCS hω).1 ξ
            ⟨ζ, fun h => (ne_of_lt hUpper) (congrArg (fun η : Direction => η.val.1) h), hζ⟩ ξ rfl
          exact congrFun (congrFun (hFields.2.symm.trans hBranches_eq.symm) x) y
    · have hLeft := hL.2.2.1
      rw [hL.2.2.2] at hLeft
      cases plusBranch <;> exact hLeft
  · intro ω hω ξ x y plusBranch
    -- Use the symmetric endpoint-to-interior argument on the right.
    have hL := hLimits ω (hCS hω).2.1 ξ plusBranch x y
    apply tendsto_right_of_face_endpoint _ ξ (faceRight ξ) _ (hFace ξ).2.2
    · intro ζ hLower hUpper
      have hζ : ζ ∈ 𝒰[g, ξ] := by
        rw [(hFace ξ).1]
        exact ⟨(hFace ξ).2.1.trans hLower.le, hUpper.le⟩
      have hFields := hConstant ω (hCS hω).1 ξ ζ hζ
      cases plusBranch with
      | false =>
          have hBranches_eq := hSigns ω (hCS hω).1 ξ
            ⟨ζ, fun h => (ne_of_gt hLower) (congrArg (fun η : Direction => η.val.1) h), hζ⟩ ξ rfl
          exact congrFun (congrFun (hFields.1.symm.trans hBranches_eq) x) y
      | true => exact congrFun (congrFun hFields.2.symm x) y
    · have hRight := hL.1
      rw [hL.2.1] at hRight
      cases plusBranch <;> exact hRight
  · intro ω hω x plusBranch
    -- Convergence of the first coordinate identifies the axis-approach filters.
    have h := hAxes ω (hCS hω).2.2.1 x plusBranch
    exact ⟨h.1.mono_left (process_axis_filter_le (1, 0) (by norm_num)),
      h.2.1.mono_left (process_axis_filter_le (1, 0) (by norm_num)),
      h.2.2.1.mono_left (process_axis_filter_le (0, 1) (by norm_num)),
      h.2.2.2.mono_left (process_axis_filter_le (0, 1) (by norm_num))⟩

end LPP.NoThreeGeodesics
