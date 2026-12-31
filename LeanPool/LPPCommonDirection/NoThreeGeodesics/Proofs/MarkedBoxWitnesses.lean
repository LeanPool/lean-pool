/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtensionSelector
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleSpans
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemann
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions

/-!
# Witnesses and ordered face intervals

A marked vertex determines a geodesic ray, its Busemann function, and a directing face. Bounds
for ordered disjoint face intervals combine the separate face counts in Proposition 6.3 of
*Geodesics with a common direction in the planar corner growth model*.
-/

public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- The positive integer box sites indexed by `0 ≤ i,j < n`, equation `eq:count`. -/
@[expose] public def markedBoxPoint (p : ℕ × ℕ) : Lattice :=
  (((p.1 : ℤ) + 1), ((p.2 : ℤ) + 1))

/-- A coordinate-escaping witness ray, its Busemann field, and its face data, `eq:mark`. -/
structure MarkedBoxWitness
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4) (g : DifferentiableShape)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (hShape : IsShapeFunction μ g.val) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment)
    (hω : ω ∈ signEqualityEvent Q.toDirectionIndexedBusemannProcess D)
    (z : Lattice) where
  /--
The geodesic ray escapes in both coordinates, so its Busemann function A_π exists as in
`eq:Api`.
-/
  ray : GeodesicBusemannRay ω
  /-- The gradient face that directs this ray, equation `eq:mark`. -/
  direction : Direction
  face_directed : IsFaceDirected g direction ray.val
  /-- Strict bracketing of the witness face, equation `eq:mark`. -/
  before : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g direction)
  after : TiltStrictlyBefore (directionTilt g direction) (directionTilt g ζ₂)
  /-- The recovering cocycle associated to this ray, equation `eq:Api`. -/
  field : RecoveringCocycle ω
  version_eq_field : geodesicBusemannVersion ω ray.val = field.val
  /-- The marked Jacobian inequality with the same `A_π` field, equation `eq:mark`. -/
  lt_jacobian : (δ : ℝ) <
    J[B⁻[Q.toDirectionIndexedBusemannProcess,direction] ω, field.val,
      B⁺[Q.toDirectionIndexedBusemannProcess, direction] ω] z

/-- A witness to `eq:mark` determines a ray, its directing face, and its Busemann function A_π. -/
theorem markedBoxWitness_of_mem
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4) (g : DifferentiableShape)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (hShape : IsShapeFunction μ g.val) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment)
    (hω : ω ∈ signEqualityEvent Q.toDirectionIndexedBusemannProcess D)
    (z : Lattice)
    (hz : ω ∈ markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z) :
    Nonempty (MarkedBoxWitness μ hμ hneg hpos g Q hShape D ζ₁ ζ₂ δ ω hω z) := by
  classical
  rcases hz with ⟨_hSign, π, hπ, _hNontrivial, ξ, hdir, hbefore, hafter, hJ⟩
  rcases hπ with ⟨u, d, σ, hExtendable, rfl⟩
  let extensionEnv : ExtendableEnvironment σ := ⟨ω, hExtendable⟩
  let πσ := eastFirstExtension σ extensionEnv
  have hSpec := (Proof.eastFirstExtension_spec σ).2.2.1 extensionEnv
  have hGeo : πσ ∈ 𝒢[ω,u] := hSpec.1
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u πσ at hGeo
  rcases hGeo with ⟨hStart, hRay, _hSegments⟩
  -- Directedness in an interior face makes both coordinates of the ray tend to infinity.
  have hEscape := faceDirectedRay_coordinates_tendsto μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
    g hShape ξ u πσ hStart hRay hdir
  have hDomain : πσ ∈ geodesicBusemannDomain ω := by
    change πσ ∈ 𝒢[ω,πσ 0] ∧
      Tendsto (fun n : ℕ => (πσ n).1) atTop atTop ∧
      Tendsto (fun n : ℕ => (πσ n).2) atTop atTop
    refine ⟨?_, hEscape⟩
    simpa [πσ, hStart] using hSpec.1
  let env : GeodesicBusemannEnvironment μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos) :=
    ⟨ω, Q.busemann_event_subset hω.1⟩
  let ray : GeodesicBusemannRay env := ⟨πσ, hDomain⟩
  -- The measurable passage limit is the recovering cocycle A_π.
  have hCharacterization := Proof.geodesicBusemann_characterization μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) env ray
  have hVersion := Proof.geodesicBusemannVersion_eq μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) env ray
  let field : RecoveringCocycle ω :=
    ⟨geodesicBusemannAlong env ray,
      ⟨hCharacterization.1.2.1, hCharacterization.1.2.2.1⟩⟩
  have hFieldVersion : geodesicBusemannVersion ω πσ = field.val := hVersion
  have hJacobian : (δ : ℝ) <
      J[B⁻[Q.toDirectionIndexedBusemannProcess,ξ] ω, field.val,
        B⁺[Q.toDirectionIndexedBusemannProcess, ξ] ω] z := by
    rw [← hFieldVersion]
    exact hJ
  exact ⟨⟨ray, ξ, hdir, hbefore, hafter, field, hFieldVersion, hJacobian⟩⟩

/-- Equal left face endpoints identify the corresponding gradient faces, `eq:face-ends`. -/
theorem gFace_left_eq_implies_eq
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hFace : ∀ ξ : Direction,
      IsCompact (gFace g ξ) ∧
        gFace g ξ = {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1)
    (hSeparate : ∀ ξ ζ : Direction,
      gFace g ξ = gFace g ζ ∨ Disjoint (gFace g ξ) (gFace g ζ))
    (ξ ζ : Direction) (hleft : (left ξ).val.1 = (left ζ).val.1) :
    gFace g ξ = gFace g ζ := by
  rcases hFace ξ with ⟨_, hIntervalξ, hBoundsξ⟩
  rcases hFace ζ with ⟨_, hIntervalζ, hBoundsζ⟩
  rcases hSeparate ξ ζ with heq | hdisjoint
  · exact heq
  · have hLeftζInξ : left ζ ∈ gFace g ξ := by
      rw [hIntervalξ]
      refine ⟨?_, ?_⟩
      · exact le_of_eq hleft
      · calc
          (left ζ).val.1 = (left ξ).val.1 := hleft.symm
          _ ≤ ξ.val.1 := hBoundsξ.1
          _ ≤ (right ξ).val.1 := hBoundsξ.2
    have hLeftζInζ : left ζ ∈ gFace g ζ := by
      rw [hIntervalζ]
      exact ⟨le_rfl, le_trans hBoundsζ.1 hBoundsζ.2⟩
    have hnot := (Set.disjoint_left.mp hdisjoint) hLeftζInξ
    exact False.elim (hnot hLeftζInζ)

/-- Equal gradient faces have equal left endpoints, `eq:face-ends`. -/
theorem gFace_eq_implies_left_eq
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hFace : ∀ ξ : Direction,
      IsCompact (gFace g ξ) ∧
        gFace g ξ = {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1)
    (ξ ζ : Direction) (heq : gFace g ξ = gFace g ζ) :
    (left ξ).val.1 = (left ζ).val.1 := by
  have hIntervalξ (η : Direction) :
      η ∈ gFace g ξ ↔ (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
    rw [(hFace ξ).2.1]
    rfl
  have hIntervalζ (η : Direction) :
      η ∈ gFace g ξ ↔ (left ζ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ζ).val.1 := by
    rw [heq, (hFace ζ).2.1]
    rfl
  have hNonempty : ∃ η : Direction, η ∈ gFace g ξ :=
    ⟨ξ, (hIntervalξ ξ).mpr (hFace ξ).2.2⟩
  exact (interval_bounds_eq_of_same_set (gFace g ξ)
    (left ξ) (right ξ) (left ζ) (right ζ)
    hIntervalξ hIntervalζ hNonempty).1

/-- Distinct ordered face intervals have strictly separated endpoints, `eq:face-ends`. -/
theorem gFace_right_lt_left_of_left_lt
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hFace : ∀ ξ : Direction,
      IsCompact (gFace g ξ) ∧
        gFace g ξ = {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1)
    (hSeparate : ∀ ξ ζ : Direction,
      gFace g ξ = gFace g ζ ∨ Disjoint (gFace g ξ) (gFace g ζ))
    (ξ ζ : Direction) (hleft : (left ξ).val.1 < (left ζ).val.1) :
    (right ξ).val.1 < (left ζ).val.1 := by
  rcases hFace ξ with ⟨_, hIntervalξ, _hBoundsξ⟩
  rcases hSeparate ξ ζ with heq | hdisjoint
  · have hleftEq := gFace_eq_implies_left_eq g left right hFace ξ ζ heq
    exact False.elim ((ne_of_lt hleft) hleftEq)
  · by_contra hnot
    have hleftLe : (left ζ).val.1 ≤ (right ξ).val.1 := le_of_not_gt hnot
    have hLeftζInξ : left ζ ∈ gFace g ξ := by
      rw [hIntervalξ]
      exact ⟨le_of_lt hleft, hleftLe⟩
    have hLeftζInζ : left ζ ∈ gFace g ζ := by
      rcases hFace ζ with ⟨_, hIntervalζ, hBoundsζ⟩
      rw [hIntervalζ]
      exact ⟨le_rfl, le_trans hBoundsζ.1 hBoundsζ.2⟩
    have hnot := (Set.disjoint_left.mp hdisjoint) hLeftζInξ
    exact False.elim (hnot hLeftζInζ)

/-- `eq:face-ends`: strict tilt order puts the indexing directions in strict coordinate order. -/
theorem direction_coordinate_lt_of_tilt
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hFace : ∀ ξ : Direction,
      IsCompact (gFace g ξ) ∧
        gFace g ξ = {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1)
    (hTilt : ∀ ξ ζ : Direction,
      (((directionTilt g ξ).1 ≤ (directionTilt g ζ).1 ∧
          (directionTilt g ζ).2 ≤ (directionTilt g ξ).2) ∧
        directionTilt g ξ ≠ directionTilt g ζ) ↔
      (right ξ).val.1 < (left ζ).val.1)
    (ξ ζ : Direction)
    (h : TiltStrictlyBefore (directionTilt g ξ) (directionTilt g ζ)) :
    ξ.val.1 < ζ.val.1 := by
  have hEndpoints := (hTilt ξ ζ).mp ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  calc
    ξ.val.1 ≤ (right ξ).val.1 := (hFace ξ).2.2.2
    _ < (left ζ).val.1 := hEndpoints
    _ ≤ ζ.val.1 := (hFace ζ).2.2.1

/--
The sum of spans of finitely many ordered disjoint face intervals is at most the bracket span,
`eq:count`.
-/
theorem sum_face_spans_le
    {ι : Type*} [LinearOrder ι] {ω : WeightEnvironment}
    (n : ℕ) (indices : Finset ι)
    (faceLeft faceRight : ι → RecoveringCocycle ω)
    (lower upper : RecoveringCocycle ω)
    (hEndpoints : cocycleSoutheastLE lower.val upper.val)
    (hStart : ∀ i ∈ indices, cocycleSoutheastLE lower.val (faceLeft i).val)
    (hWithin : ∀ i ∈ indices,
      cocycleSoutheastLE (faceLeft i).val (faceRight i).val)
    (hEnd : ∀ i ∈ indices, cocycleSoutheastLE (faceRight i).val upper.val)
    (hCross : ∀ i ∈ indices, ∀ j ∈ indices, i < j →
      cocycleSoutheastLE (faceRight i).val (faceLeft j).val) :
    (∑ i ∈ indices, cocycleSpan (faceLeft i).val (faceRight i).val n) ≤
      cocycleSpan lower.val upper.val n := by
  classical
  suffices hAll : ∀ k, ∀ (s : Finset ι), s.card = k →
      ∀ (lo hi : RecoveringCocycle ω),
        cocycleSoutheastLE lo.val hi.val →
        (∀ i ∈ s, cocycleSoutheastLE lo.val (faceLeft i).val) →
        (∀ i ∈ s, cocycleSoutheastLE (faceLeft i).val (faceRight i).val) →
        (∀ i ∈ s, cocycleSoutheastLE (faceRight i).val hi.val) →
        (∀ i ∈ s, ∀ j ∈ s, i < j →
          cocycleSoutheastLE (faceRight i).val (faceLeft j).val) →
        (∑ i ∈ s, cocycleSpan (faceLeft i).val (faceRight i).val n) ≤
          cocycleSpan lo.val hi.val n from
    hAll indices.card indices rfl lower upper hEndpoints hStart hWithin hEnd hCross
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro s hs lo hi hlohi hstart hwithin hend hcross
      by_cases hne : s.Nonempty
      · let a := s.min' hne
        let rest := s.erase a
        have ha : a ∈ s := Finset.min'_mem s hne
        have hrestCard : rest.card < k := by
          simpa [rest, hs] using Finset.card_erase_lt_of_mem ha
        have hmin : ∀ b ∈ rest, a < b := by
          intro b hb
          have hb' := Finset.mem_erase.mp hb
          have hle := Finset.min'_le s b hb'.2
          exact lt_of_le_of_ne hle hb'.1.symm
        have hsum :
            (∑ i ∈ s, cocycleSpan (faceLeft i).val (faceRight i).val n) =
              cocycleSpan (faceLeft a).val (faceRight a).val n +
                ∑ i ∈ rest, cocycleSpan (faceLeft i).val (faceRight i).val n := by
          simpa only [rest] using
            (Finset.add_sum_erase s
              (fun i => cocycleSpan (faceLeft i).val (faceRight i).val n) ha).symm
        have hRest := ih rest.card hrestCard rest rfl
          (faceRight a) hi (hend a ha)
          (by
            intro b hb
            exact hcross a ha b (Finset.mem_of_mem_erase hb) (hmin b hb))
          (by
            intro b hb
            exact hwithin b (Finset.mem_of_mem_erase hb))
          (by
            intro b hb
            exact hend b (Finset.mem_of_mem_erase hb))
          (by
            intro b hb c hc hbc
            exact hcross b (Finset.mem_of_mem_erase hb)
              c (Finset.mem_of_mem_erase hc) hbc)
        have hStartNonneg := cocycleSpan_nonneg lo.val (faceLeft a).val
          lo.property.1 (faceLeft a).property.1 (hstart a ha) n
        have hSpan1 := cocycleSpan_add lo.val (faceLeft a).val (faceRight a).val n
        have hSpan2 := cocycleSpan_add lo.val (faceRight a).val hi.val n
        have hDecompose : cocycleSpan lo.val hi.val n =
            cocycleSpan lo.val (faceLeft a).val n +
              cocycleSpan (faceLeft a).val (faceRight a).val n +
              cocycleSpan (faceRight a).val hi.val n := by
          rw [hSpan2, hSpan1]
        rw [hsum]
        rw [hDecompose]
        linarith
      · have hEmpty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hEmpty]
        simp only [Finset.sum_empty]
        exact cocycleSpan_nonneg lo.val hi.val lo.property.1 hi.property.1 hlohi n

end LPP.NoThreeGeodesics
