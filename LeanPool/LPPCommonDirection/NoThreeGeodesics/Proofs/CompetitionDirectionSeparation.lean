/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveringPathOrder
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SignedPathSteps
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.GeodesicTailPassage
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionTiltProperties
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry

/-!
# Splitting rays and separating faces

Distinct ordered rays split north and east at their first divergence. Face separation and a
sequence approaching the east axis give disjoint brackets for exceptional directions. This
supports Remark 4.4(3) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- A tail of a face-directed geodesic remains in the same face, supporting Remark 4.4(3). -/
theorem mem_faceDirectedGeodesics_tail
    (ω : WeightEnvironment) (g : DifferentiableShape) (ξ : Direction)
    (u : Lattice) (π : ℕ → Lattice)
    (hπ : π ∈ faceDirectedGeodesics ω g ξ u) (k : ℕ) :
    (fun n => π (k + n)) ∈ faceDirectedGeodesics ω g ξ (π k) := by
  change π ∈ 𝒢[ω,u] ∧
      IsDirectedInto π (Subtype.val '' 𝒰[g, ξ]) at hπ
  rcases hπ with ⟨hπGeo, hdirected⟩
  have htailGeo :=
    GeodesicGeometry.isSemiInfiniteGeodesic_tail ω u π hπGeo k
  have htailDirected : IsDirectedInto (fun n => π (k + n))
      (Subtype.val '' 𝒰[g, ξ]) :=
    (GeodesicGeometry.isDirectedInto_tail_iff ω u π hπGeo
      k (Subtype.val '' 𝒰[g, ξ])).mpr hdirected
  exact ⟨htailGeo, htailDirected⟩

private theorem first_split_of_distinct_rays
    (u : Lattice) (π ρ : ℕ → Lattice)
    (hπstart : π 0 = u) (hπstep : IsUpRightRay π)
    (hρstart : ρ 0 = u) (hρstep : IsUpRightRay ρ)
    (hne : π ≠ ρ) :
    ∃ k, π k = ρ k ∧
      (π (k + 1) = π k + e₁ ∧ ρ (k + 1) = ρ k + e₂ ∨
        π (k + 1) = π k + e₂ ∧ ρ (k + 1) = ρ k + e₁) ∧
      ∀ j ≤ k, π j = ρ j := by
  have hdiff : ∃ n, π n ≠ ρ n := by
    by_contra h
    apply hne
    funext n
    exact not_not.mp ((not_exists.mp h) n)
  let N := Nat.find hdiff
  have hNdiff : π N ≠ ρ N := Nat.find_spec hdiff
  have hNpos : 0 < N := by
    by_contra h
    have hzero : N = 0 := by omega
    have hzeroDiff : π 0 ≠ ρ 0 := by simpa [N, hzero] using hNdiff
    exact hzeroDiff (hπstart.trans hρstart.symm)
  let k := N - 1
  have hN : N = k + 1 := by dsimp [k]; omega
  have hprev : π k = ρ k := by
    apply not_not.mp
    intro hneq
    have hkN : k < N := by dsimp [k]; omega
    exact Nat.find_min hdiff hkN hneq
  have hπnext : π (k + 1) = π k + e₁ ∨ π (k + 1) = π k + e₂ := by
    simpa only [Nat.add_assoc] using hπstep k
  have hρnext : ρ (k + 1) = ρ k + e₁ ∨ ρ (k + 1) = ρ k + e₂ := by
    simpa only [Nat.add_assoc] using hρstep k
  have hnextNe : π (k + 1) ≠ ρ (k + 1) := by simpa [hN] using hNdiff
  have horientation :
      (π (k + 1) = π k + e₁ ∧ ρ (k + 1) = ρ k + e₂) ∨
        (π (k + 1) = π k + e₂ ∧ ρ (k + 1) = ρ k + e₁) := by
    rcases hπnext with he | hn <;> rcases hρnext with he' | hn'
    · exact False.elim (hnextNe (by rw [he, he', hprev]))
    · exact Or.inl ⟨he, hn'⟩
    · exact Or.inr ⟨hn, he'⟩
    · exact False.elim (hnextNe (by rw [hn, hn', hprev]))
  refine ⟨k, hprev, horientation, ?_⟩
  intro j hj
  by_contra hneq
  have hjN : j < N := by dsimp [k] at hj; omega
  exact Nat.find_min hdiff hjN hneq

/-- Ordered distinct up-right rays split north/east at their first divergence, supporting Remark
4.4(3). -/
theorem first_split_of_ordered_rays
    (u : Lattice) (π ρ : ℕ → Lattice)
    (hπstart : π 0 = u) (hπstep : IsUpRightRay π)
    (hρstart : ρ 0 = u) (hρstep : IsUpRightRay ρ)
    (hne : π ≠ ρ)
    (horder : ∀ n, (π n).1 ≤ (ρ n).1) :
    ∃ k, π k = ρ k ∧ π (k + 1) = π k + e₂ ∧
      ρ (k + 1) = ρ k + e₁ ∧ ∀ j ≤ k, π j = ρ j := by
  obtain ⟨k, hsame, hsteps, hprefix⟩ :=
    first_split_of_distinct_rays u π ρ hπstart hπstep hρstart hρstep hne
  refine ⟨k, hsame, ?_, ?_, hprefix⟩
  · rcases hsteps with ⟨he, hn⟩ | ⟨hn, he⟩
    · have hbad := horder (k + 1)
      rw [he, hn, hsame] at hbad
      simp only [latticeEast, latticeNorth, Prod.fst_add] at hbad
      omega
    · exact hn
  · rcases hsteps with ⟨he, hn⟩ | ⟨hn, he⟩
    · have hbad := horder (k + 1)
      rw [he, hn, hsame] at hbad
      simp only [latticeEast, latticeNorth, Prod.fst_add] at hbad
      omega
    · exact he

/-- Two distinct geodesics in one face yield an immediate split at a descendant root, Remark
4.4(3). -/
theorem distinct_face_geodesics_give_initial_split
    (ω : WeightEnvironment) (g : DifferentiableShape) (ξ : Direction)
    (u : Lattice) (π ρ : ℕ → Lattice)
    (hπ : π ∈ faceDirectedGeodesics ω g ξ u)
    (hρ : ρ ∈ faceDirectedGeodesics ω g ξ u)
    (hne : π ≠ ρ) :
    ∃ z, u ≤ z ∧ HasInitialSplit ω g ξ z := by
  have hπcopy := hπ
  have hρcopy := hρ
  change π ∈ 𝒢[ω,u] ∧ _ at hπcopy
  change ρ ∈ 𝒢[ω,u] ∧ _ at hρcopy
  obtain ⟨⟨hπstart, hπstep, _⟩, _⟩ := hπcopy
  obtain ⟨⟨hρstart, hρstep, _⟩, _⟩ := hρcopy
  obtain ⟨k, hsame, hsteps, _hprefix⟩ :=
    first_split_of_distinct_rays u π ρ hπstart hπstep hρstart hρstep hne
  let z := π k
  let πtail : ℕ → Lattice := fun n => π (k + n)
  let ρtail : ℕ → Lattice := fun n => ρ (k + n)
  have hπtail : πtail ∈ faceDirectedGeodesics ω g ξ z := by
    simpa [πtail, z, hsame] using mem_faceDirectedGeodesics_tail ω g ξ u π hπ k
  have hρtail : ρtail ∈ faceDirectedGeodesics ω g ξ z := by
    simpa [ρtail, z, hsame] using mem_faceDirectedGeodesics_tail ω g ξ u ρ hρ k
  have huZ : u ≤ z := by
    change u ≤ π k
    rw [← hπstart]
    exact hπstep.monotone (Nat.zero_le k)
  refine ⟨z, huZ, ?_⟩
  have hπone : πtail 1 = π (k + 1) := by simp [πtail]
  have hρone : ρtail 1 = ρ (k + 1) := by simp [ρtail]
  rcases hsteps with ⟨he, hn⟩ | ⟨hn, he⟩
  · refine ⟨πtail, hπtail, ρtail, hρtail, ?_, ?_⟩
    · simpa [hπone, z, hsame] using he
    · simpa [hρone, z, hsame] using hn
  · refine ⟨ρtail, hρtail, πtail, hπtail, ?_, ?_⟩
    · simpa [hρone, z, hsame] using he
    · simpa [hπone, z, hsame] using hn

/-- The north-tie path lies west of the east-tie path for one recovering cocycle, supporting
Remark 4.4(3). -/
theorem signedCocyclePath_north_le_east
    (ω : WeightEnvironment) (B : LatticeField)
    (hAdd : isAdditive B) (hRec : recoversEnvironment ω B)
    (u : Lattice) (n : ℕ) :
    (GeodesicGeometry.signedCocyclePath B false u n).1 ≤
      (GeodesicGeometry.signedCocyclePath B true u n).1 := by
  have hRight := GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
    ω B hAdd hRec false u
  have hCal :=
    GeodesicGeometry.signedCocyclePath_calibrated ω B hRec false u
  exact (calibrated_ray_between_recovering_paths
    ω B hRec u (GeodesicGeometry.signedCocyclePath B false u)
    hRight.2.1 rfl hCal n).2

/-- Rays directed into strictly separated faces cannot be the same path, supporting Remark 4.4(3).
-/
theorem different_face_rays_ne
    (g : DifferentiableShape)
    (left right : Direction → Direction)
    (hInterval : ∀ ξ : Direction,
      𝒰[g, ξ] = {η | (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1})
    (ξ ζ : Direction) (u : Lattice) (π ρ : ℕ → Lattice)
    (hπstart : π 0 = u) (hπray : IsUpRightRay π)
    (hπdirected : IsFaceDirected g ξ π)
    (hρstart : ρ 0 = u) (hρray : IsUpRightRay ρ)
    (hρdirected : IsFaceDirected g ζ ρ)
    (hseparate : (right ξ).val.1 < (left ζ).val.1) : π ≠ ρ := by
  intro hEq
  change IsDirectedInto π (Subtype.val '' 𝒰[g, ξ]) at hπdirected
  change IsDirectedInto ρ (Subtype.val '' 𝒰[g, ζ]) at hρdirected
  let ratio (γ : ℕ → Lattice) : ℕ → ℝ :=
    fun n => (((γ n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)
  have hBoundsπ := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u π hπstart hπray (𝒰[g, ξ]) (left ξ) (right ξ)
    (fun η hη => by
      have h := hη
      rw [hInterval ξ] at h
      change (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 at h
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) hπdirected
  have hBoundsρ := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u ρ hρstart hρray (𝒰[g, ζ]) (left ζ) (right ζ)
    (fun η hη => by
      have h := hη
      rw [hInterval ζ] at h
      change (left ζ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ζ).val.1 at h
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) hρdirected
  have hData := ordinary_ray_normalized_cluster_bounds u π hπstart hπray
  have hRatioBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (ratio π) :=
    isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun n => (hData.1 n).1)
  have hRatioAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (ratio π) :=
    isBoundedUnder_of_eventually_le
      (Filter.Eventually.of_forall fun n => (hData.1 n).2)
  have hLiminfLimsup : liminf (ratio π) atTop ≤ limsup (ratio π) atTop :=
    liminf_le_limsup hRatioAbove hRatioBelow
  have hρLower : (left ζ).val.1 ≤ liminf (ratio π) atTop := by
    simpa [ratio, hEq] using hBoundsρ.1
  have hπUpper : limsup (ratio π) atTop ≤ (right ξ).val.1 := by
    exact hBoundsπ.2
  have hseparateReal : ((right ξ).val.1 : ℝ) < ((left ζ).val.1 : ℝ) := by
    exact_mod_cast hseparate
  exact (not_le_of_gt hseparateReal)
    (le_trans hρLower (le_trans hLiminfLimsup hπUpper))

/-- A deterministic sequence of interior directions increasing to the east axis, supporting
the disjoint face brackets for Remark 4.4(3). -/
noncomputable def eastApproachSequence (n : ℕ) : Direction := by
  let r : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
  let s : ℝ := 1 / ((n : ℝ) + 2)
  have hr0 : 0 < r := by
    dsimp [r]
    exact div_pos (by positivity) (by positivity)
  have hs0 : 0 < s := by
    dsimp [s]
    exact div_pos one_pos (by positivity)
  have hsum : r + s = 1 := by
    dsimp [r, s]
    field_simp
    ring
  refine ⟨(Real.toNNReal r, Real.toNNReal s), ?_⟩
  refine ⟨Real.toNNReal_pos.mpr hr0, Real.toNNReal_pos.mpr hs0, ?_⟩
  rw [Real.coe_toNNReal _ hr0.le, Real.coe_toNNReal _ hs0.le]
  exact hsum

/-- First-coordinate formula for the deterministic bracket sequence, supporting Remark 4.4(3). -/
theorem eastApproachSequence_fst (n : ℕ) :
    ((eastApproachSequence n).val.1 : ℝ) =
      1 - 1 / ((n : ℝ) + 2) := by
  change (Real.toNNReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℝ) = _
  rw [Real.coe_toNNReal]
  · field_simp
    ring
  · exact div_nonneg (by positivity) (by positivity)

/-- The bracket directions are strictly ordered, supporting Remark 4.4(3). -/
theorem strictMono_eastApproachSequence_fst : StrictMono
    (fun n : ℕ => ((eastApproachSequence n).val.1 : ℝ)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [eastApproachSequence_fst, eastApproachSequence_fst]
  have hCast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
  rw [hCast]
  ring_nf
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hden' : 0 < (n : ℝ) + 3 := by positivity
  have hInv : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) := by
    apply (div_lt_div_iff₀ hden' hden).2
    nlinarith
  ring_nf at hInv
  linarith

/-- The deterministic bracket sequence tends to the east endpoint, supporting Remark 4.4(3). -/
theorem tendsto_eastApproachSequence_fst :
    Tendsto (fun n : ℕ => ((eastApproachSequence n).val.1 : ℝ))
      atTop (𝓝 1) := by
  have hIndex : Tendsto (fun n : ℕ => n + 2) atTop atTop :=
    Filter.tendsto_add_atTop_nat 2
  have hRecip : Tendsto
      (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hIndex)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hSub : Tendsto
      (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) :=
    by simpa only [sub_zero] using hOne.sub hRecip
  simpa only [eastApproachSequence_fst] using hSub

/-- Every compact face misses a later direction of the bracket sequence, supporting Remark 4.4(3).
-/
theorem exists_later_direction_outside_face
    (g : DifferentiableShape)
    (left right : Direction → Direction)
    (hInterval : ∀ ξ : Direction,
      𝒰[g, ξ] = {η | (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1})
    (i : ℕ) :
    ∃ j, i < j ∧ eastApproachSequence j ∉
      𝒰[g, eastApproachSequence i] := by
  have hRightSum :
      ((right (eastApproachSequence i)).val.1 : ℝ) +
        ((right (eastApproachSequence i)).val.2 : ℝ) = 1 :=
    (right (eastApproachSequence i)).property.2.2
  have hRightSecond : 0 < ((right (eastApproachSequence i)).val.2 : ℝ) :=
    (right (eastApproachSequence i)).property.2.1
  have hRightLtOne : ((right (eastApproachSequence i)).val.1 : ℝ) < 1 := by
    linarith
  have hEventually : ∀ᶠ n : ℕ in atTop,
      ((right (eastApproachSequence i)).val.1 : ℝ) <
        ((eastApproachSequence n).val.1 : ℝ) :=
    (tendsto_order.mp tendsto_eastApproachSequence_fst).1 _ hRightLtOne
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEventually
  let j := max (i + 1) N
  refine ⟨j, ?_, ?_⟩
  · dsimp [j]
    omega
  · intro hmem
    have hcoords := hmem
    rw [hInterval (eastApproachSequence i)] at hcoords
    change (left (eastApproachSequence i)).val.1 ≤
        (eastApproachSequence j).val.1 ∧
      (eastApproachSequence j).val.1 ≤
        (right (eastApproachSequence i)).val.1 at hcoords
    have hj : N ≤ j := by dsimp [j]; omega
    have hlarge := hN j hj
    have hcoordsReal :
        ((eastApproachSequence j).val.1 : ℝ) ≤
          ((right (eastApproachSequence i)).val.1 : ℝ) := by
      exact_mod_cast hcoords.2
    exact (not_le_of_gt hlarge) hcoordsReal

end LPP.NoThreeGeodesics
