/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibratingDirectionSubsequence
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.LiminfDirectionRepresentative

/-!
# Limits of calibrations on growing prefixes

Calibration on successively longer geodesic prefixes passes to a single limiting Busemann
branch. The limiting face agrees with the original directing face, completing the second step in
the proof of Theorem 4.1 of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open Filter Set MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem tendsto_of_direction_coordinate
    (ξ : ℕ → Direction) (s : ℝ) (hspos : 0 < s) (hslt : s < 1)
    (h : Tendsto (fun n => directionCoordinate (ξ n)) atTop (𝓝 s)) :
    Tendsto ξ atTop (𝓝 (directionCoordinateHomeomorph.symm ⟨s, hspos, hslt⟩)) := by
  let H := directionCoordinateHomeomorph
  have hLift : Tendsto (fun n => H (ξ n)) atTop (𝓝 ⟨s, hspos, hslt⟩) :=
    tendsto_subtype_rng.2 h
  exact ((H.symm.continuous.tendsto _).comp hLift).congr'
    (Filter.Eventually.of_forall fun n => H.symm_apply_apply (ξ n))

private theorem coordinate_of_inverse (s : ℝ) (hspos : 0 < s) (hslt : s < 1) :
    directionCoordinate (directionCoordinateHomeomorph.symm ⟨s, hspos, hslt⟩) = s :=
  congrArg Subtype.val (directionCoordinateHomeomorph.apply_symm_apply ⟨s, hspos, hslt⟩)

private theorem limit_of_eventually_constant (f : ℕ → ℝ) (a : ℝ) {b : ℝ}
    (h : Tendsto f atTop (𝓝 b)) (heq : ∀ᶠ n in atTop, f n = a) : b = a :=
  tendsto_nhds_unique (h.congr' heq) tendsto_const_nhds

/--
Calibration on growing prefixes passes to one limiting branch, whose face agrees with the
original directed face (`eq:Pm`, Section 6.3, Step 2).
-/
theorem exists_branch_calibration_limit_of_prefixes
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : DifferentiableShape} (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (hShape : IsShapeFunction μ g.1)
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (ω : WeightEnvironment) (hω : ω ∈ Q.event)
    (u : Lattice) (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u])
    (ξ : Direction) (hDirected : IsFaceDirected g ξ π)
    (m₀ : ℕ)
    (hEast : ∃ k < m₀, π (k + 1) = π k + e₁)
    (hNorth : ∃ k < m₀, π (k + 1) = π k + e₂)
    (ξseq : ℕ → Direction) (sign : ℕ → Bool)
    (hPrefixCalibration : ∀ m, m₀ ≤ m → ∀ k < m,
      (if sign m then Q.plus (ξseq m) ω else Q.minus (ξseq m) ω)
        (π k) (π (k + 1)) = ω (π k)) :
    ∃ ξ' : Direction, ∃ sign' : Bool,
      CalibratesRay ω (if sign' then Q.plus ξ' ω else Q.minus ξ' ω) π ∧
      IsFaceDirected g ξ' π ∧ gFace g ξ' = gFace g ξ := by
  classical
  -- Select a constant-sign monotone subsequence with an interior limit.
  obtain ⟨φ, hφ, plusBranch, s, _hsign, hmono, hcoord, hspos, hslt, hcal⟩ :=
    exists_monotone_calibrating_subsequence
      hμ hmoment Q ω hω π m₀ hEast hNorth ξseq sign hPrefixCalibration
  let coordHomeo := LPP.Busemann.directionCoordinateHomeomorph
  let ξlim : Direction := coordHomeo.symm ⟨s, ⟨hspos, hslt⟩⟩
  let ξsub : ℕ → Direction := fun n => ξseq (m₀ + φ n)
  let f : ℕ → ℝ := fun n => directionCoordinate (ξsub n)
  have hcoordSub : Tendsto f atTop (𝓝 s) := by
    simpa only [f, ξsub] using hcoord
  have hξlimCoord := coordinate_of_inverse s hspos hslt
  have hξsubTendsto := tendsto_of_direction_coordinate ξsub s hspos hslt hcoordSub
  obtain ⟨faceLeft, faceRight, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  have hIntervalSelf := (hInterval ξlim ξlim).mp (by rfl)
  let faceIndices : Set ℕ := {n | ξsub n ∈ gFace g ξlim}
  -- A fixed edge eventually lies in every calibrated prefix of the subsequence.
  have hCalibratesOfLimit (B : LatticeField)
      (hLimits : ∀ k : ℕ, Tendsto
        (fun n => if plusBranch then Q.plus (ξsub n) ω (π k) (π (k + 1))
          else Q.minus (ξsub n) ω (π k) (π (k + 1))) atTop
        (𝓝 (B (π k) (π (k + 1))))) : CalibratesRay ω B π := by
    intro k
    have hLarge : ∀ᶠ n : ℕ in atTop, k + 1 ≤ φ n :=
      (tendsto_atTop.1 hφ.tendsto_atTop) (k + 1)
    have hCalibrated : ∀ᶠ n : ℕ in atTop,
        (if plusBranch then Q.plus (ξsub n) ω (π k) (π (k + 1))
          else Q.minus (ξsub n) ω (π k) (π (k + 1))) = ω (π k) := by
      filter_upwards [hLarge] with n hn
      have hk : k < m₀ + φ n := by omega
      cases plusBranch <;> simpa [ξsub] using hcal n k hk
    exact limit_of_eventually_constant _ _ (hLimits k) hCalibrated
  -- Section 6.3: recurrence in the limiting face or eventual exclusion.
  have hBranchCalibration :
      ∃ sign' : Bool,
        CalibratesRay ω (if sign' then Q.plus ξlim ω else Q.minus ξlim ω) π := by
    by_cases hFaceInfinite : faceIndices.Infinite
    · -- Case 1 of Section 6.3: recurrence in the limiting face.
      have hCalibration :
          CalibratesRay ω (if plusBranch then Q.plus ξlim ω else Q.minus ξlim ω) π := by
        intro k
        have hLarge : ∀ᶠ n : ℕ in atTop, k + 1 ≤ φ n :=
          (tendsto_atTop.1 hφ.tendsto_atTop) (k + 1)
        obtain ⟨N, hN⟩ := eventually_atTop.1 hLarge
        obtain ⟨n, hn, hnLarge⟩ := hFaceInfinite.exists_gt N
        have hφLarge := hN n hnLarge.le
        have hk : k < m₀ + φ n := by omega
        have hSameFace : ξsub n ∈ gFace g ξlim := by
          change n ∈ faceIndices
          exact hn
        have hConstant := Q.constant_on_face ω hω ξlim (ξsub n) hSameFace
        have hBranchEq :
            (if plusBranch then Q.plus ξlim ω else Q.minus ξlim ω) =
              (if plusBranch then Q.plus (ξsub n) ω else Q.minus (ξsub n) ω) := by
          cases plusBranch
          · exact hConstant.1
          · exact hConstant.2
        rw [hBranchEq]
        exact hcal n k hk
      exact ⟨plusBranch, hCalibration⟩
    · -- Case 2 of Section 6.3: eventual exclusion and endpoint approach.
      have hFaceFinite : faceIndices.Finite := by
        by_contra hNotFinite
        exact hFaceInfinite (Set.infinite_coe_iff.mp
          (not_finite_iff_infinite.mp hNotFinite))
      have hOutside : ∀ᶠ n : ℕ in atTop, ξsub n ∉ gFace g ξlim := by
        have hCofinite := hFaceFinite.eventually_cofinite_notMem
        exact hCofinite.filter_mono atTop_le_cofinite
      have hLeftSelf : ((faceLeft ξlim).1.1 : ℝ) ≤ s := by
        rw [← hξlimCoord]
        exact_mod_cast hIntervalSelf.1
      have hRightSelf : s ≤ ((faceRight ξlim).1.1 : ℝ) := by
        rw [← hξlimCoord]
        exact_mod_cast hIntervalSelf.2
      rcases hmono with hMonotone | hAntitone
      · -- The sequence approaches the left endpoint of its face.
        have hcoordLe (n : ℕ) : f n ≤ s := hMonotone.ge_of_tendsto hcoordSub n
        have hLeftEndpoint : ((faceLeft ξlim).1.1 : ℝ) = s := by
          apply le_antisymm hLeftSelf
          by_contra hnot
          have hleftlt : ((faceLeft ξlim).1.1 : ℝ) < s := lt_of_not_ge hnot
          have hnear : ∀ᶠ n : ℕ in atTop, ((faceLeft ξlim).1.1 : ℝ) < f n :=
            hcoordSub.eventually (Ioi_mem_nhds hleftlt)
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hnear.and hOutside)
          have hnearN := (hN N le_rfl).1
          have hout := (hN N le_rfl).2
          have hlow : (faceLeft ξlim).1.1 ≤ (ξsub N).1.1 := by
            exact_mod_cast hnearN.le
          have huppReal : ((ξsub N).1.1 : ℝ) ≤ ((faceRight ξlim).1.1 : ℝ) :=
            hcoordLe N |>.trans hRightSelf
          have hupp : (ξsub N).1.1 ≤ (faceRight ξlim).1.1 := by
            exact_mod_cast huppReal
          exact hout ((hInterval ξlim (ξsub N)).2 ⟨hlow, hupp⟩)
        have hFaceLeft : faceLeft ξlim = ξlim :=
          interiorDirection_eq_of_first_coordinate (hLeftEndpoint.trans hξlimCoord.symm)
        -- Eventual exclusion makes the approach strict at this same face endpoint.
        have hLeftSide : ∀ᶠ n : ℕ in atTop,
            ξsub n ∈ {ζ : Direction | ζ.1.1 < ξlim.1.1} := by
          filter_upwards [hOutside] with n hn
          have hle : (ξsub n).1.1 ≤ ξlim.1.1 := by
            apply NNReal.coe_le_coe.mp
            change f n ≤ directionCoordinate ξlim
            rw [hξlimCoord]
            exact hcoordLe n
          change (ξsub n).1.1 < ξlim.1.1
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hlow : (faceLeft ξlim).1.1 ≤ (ξsub n).1.1 := by
              rw [hFaceLeft, heq]
            have hupp : (ξsub n).1.1 ≤ (faceRight ξlim).1.1 :=
              hle.trans hIntervalSelf.2
            exact (hn ((hInterval ξlim (ξsub n)).2 ⟨hlow, hupp⟩)).elim
          · exact hlt
        have hseqWithin : Tendsto ξsub atTop
            (𝓝[{ζ : Direction | ζ.1.1 < ξlim.1.1}] ξlim) :=
          tendsto_nhdsWithin_iff.mpr ⟨hξsubTendsto, hLeftSide⟩
        have hCalibration : CalibratesRay ω (Q.minus ξlim ω) π := by
          apply hCalibratesOfLimit
          intro k
          simpa only [Function.comp_def] using
            (Q.left_limit_on_event ω hω ξlim (π k) (π (k + 1)) plusBranch).comp hseqWithin
        exact ⟨false, hCalibration⟩
      · -- The sequence approaches the right endpoint of its face.
        have hcoordGe (n : ℕ) : s ≤ f n := hAntitone.le_of_tendsto hcoordSub n
        have hRightEndpoint : ((faceRight ξlim).1.1 : ℝ) = s := by
          apply le_antisymm
          · by_contra hnot
            have hrightlt : s < ((faceRight ξlim).1.1 : ℝ) := lt_of_not_ge hnot
            have hnear : ∀ᶠ n : ℕ in atTop, f n < ((faceRight ξlim).1.1 : ℝ) :=
              hcoordSub.eventually (Iio_mem_nhds hrightlt)
            obtain ⟨N, hN⟩ := eventually_atTop.1 (hnear.and hOutside)
            have hnearN := (hN N le_rfl).1
            have hout := (hN N le_rfl).2
            have hlowReal : ((faceLeft ξlim).1.1 : ℝ) ≤ ((ξsub N).1.1 : ℝ) :=
              hLeftSelf.trans (hcoordGe N)
            have hlow : (faceLeft ξlim).1.1 ≤ (ξsub N).1.1 := by
              exact_mod_cast hlowReal
            have hupp : (ξsub N).1.1 ≤ (faceRight ξlim).1.1 := by
              exact_mod_cast hnearN.le
            exact hout ((hInterval ξlim (ξsub N)).2 ⟨hlow, hupp⟩)
          · exact hRightSelf
        have hFaceRight : faceRight ξlim = ξlim :=
          interiorDirection_eq_of_first_coordinate (hRightEndpoint.trans hξlimCoord.symm)
        -- The decreasing subsequence approaches the identified right endpoint.
        have hRightSide : ∀ᶠ n : ℕ in atTop,
            ξsub n ∈ {ζ : Direction | ξlim.1.1 < ζ.1.1} := by
          filter_upwards [hOutside] with n hn
          have hge : ξlim.1.1 ≤ (ξsub n).1.1 := by
            apply NNReal.coe_le_coe.mp
            change directionCoordinate ξlim ≤ f n
            rw [hξlimCoord]
            exact hcoordGe n
          change ξlim.1.1 < (ξsub n).1.1
          rcases eq_or_lt_of_le hge with heq | hlt
          · have hlow : (faceLeft ξlim).1.1 ≤ (ξsub n).1.1 :=
              hIntervalSelf.1.trans hge
            have hupp : (ξsub n).1.1 ≤ (faceRight ξlim).1.1 := by
              rw [← heq, hFaceRight]
            exact (hn ((hInterval ξlim (ξsub n)).2 ⟨hlow, hupp⟩)).elim
          · exact hlt
        have hseqWithin : Tendsto ξsub atTop
            (𝓝[{ζ : Direction | ξlim.1.1 < ζ.1.1}] ξlim) :=
          tendsto_nhdsWithin_iff.mpr ⟨hξsubTendsto, hRightSide⟩
        have hCalibration : CalibratesRay ω (Q.plus ξlim ω) π := by
          apply hCalibratesOfLimit
          intro k
          simpa only [Function.comp_def] using
            (Q.right_limit_on_event ω hω ξlim (π k) (π (k + 1)) plusBranch).comp hseqWithin
        exact ⟨true, hCalibration⟩
  obtain ⟨sign', hCal⟩ := hBranchCalibration
  have hDirectedLim : IsFaceDirected g ξlim π :=
    Q.calibrated_directed ω hω ξlim u π hπ (by
      cases sign'
      · exact Or.inl hCal
      · exact Or.inr hCal)
  -- The liminf direction belongs to both directing faces.
  have hFaceEq : gFace g ξlim = gFace g ξ := by
    obtain ⟨_, _, ζOld, _, _, _, hOldCoordinate, hOldFace⟩ :=
      liminfEastCoordinate_mem_face_of_directed
        μ hμ hmoment g hShape ω u π hπ ξ hDirected
    obtain ⟨_, _, ζNew, _, _, _, hNewCoordinate, hNewFace⟩ :=
      liminfEastCoordinate_mem_face_of_directed
        μ hμ hmoment g hShape ω u π hπ ξlim hDirectedLim
    have hCoordinate : (ζOld.1.1 : ℝ) = (ζNew.1.1 : ℝ) :=
      hOldCoordinate.trans hNewCoordinate.symm
    have hDirection : ζOld = ζNew := interiorDirection_eq_of_first_coordinate hCoordinate
    have hOldGradient : shapeGradient g ζOld = shapeGradient g ξ := by
      change shapeGradient g ζOld = shapeGradient g ξ at hOldFace
      exact hOldFace
    have hNewGradient : shapeGradient g ζNew = shapeGradient g ξlim := by
      change shapeGradient g ζNew = shapeGradient g ξlim at hNewFace
      exact hNewFace
    have hGradient : shapeGradient g ξlim = shapeGradient g ξ := by
      calc
        shapeGradient g ξlim = shapeGradient g ζNew := hNewGradient.symm
        _ = shapeGradient g ζOld := congrArg (shapeGradient g) hDirection.symm
        _ = shapeGradient g ξ := hOldGradient
    ext ζ
    change shapeGradient g ζ = shapeGradient g ξlim ↔
      shapeGradient g ζ = shapeGradient g ξ
    rw [hGradient]
  exact ⟨ξlim, sign', hCal, hDirectedLim, hFaceEq⟩

end LPP.NoThreeGeodesics
