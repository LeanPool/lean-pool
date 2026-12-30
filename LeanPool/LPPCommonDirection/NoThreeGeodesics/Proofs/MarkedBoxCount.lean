/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleSpans
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FiniteWitnessChains
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.OneFaceCount
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedSites
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedBoxWitnesses

/-!
# Counting marked vertices in a box

The number of marked vertices in a finite box is bounded by a quadratic cocycle span. The proof
groups witnesses by their gradient faces and applies the one-face estimate from Proposition 6.3
of *Geodesics with a common direction in the planar corner growth model*.
-/

public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem count_marked_fibre
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4) (g : DifferentiableShape)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (hShape : IsShapeFunction μ g.val) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment)
    (hω : ω ∈ signEqualityEvent Q.toDirectionIndexedBusemannProcess D)
    (n : ℕ) (marked : Finset Lattice) (hMarkedBox : marked ⊆ positiveBox n)
    (witness : ∀ p : {p // p ∈ marked},
      MarkedBoxWitness μ hμ hneg hpos g Q hShape D ζ₁ ζ₂ δ ω hω p.val)
    (selected : Finset {p // p ∈ marked}) (ξ : Direction)
    (hSameFace : ∀ p ∈ selected, gFace g (witness p).direction = gFace g ξ)
    (hBranchEq : ∀ p ∈ selected,
      Q.minus (witness p).direction ω = Q.minus ξ ω ∧ Q.plus (witness p).direction ω = Q.plus ξ ω) :
    (δ : ℝ) * (selected.card : ℝ) ≤ cocycleSpan (Q.minus ξ ω) (Q.plus ξ ω) n ^ 2 := by
  classical
  let P := Q.toDirectionIndexedBusemannProcess
  let env : GeodesicBusemannEnvironment μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos) :=
    ⟨ω, Q.busemann_event_subset hω.1⟩
  let faceLower : RecoveringCocycle ω :=
    ⟨B⁻[P, ξ] ω, ⟨(Q.cocycles_on_event ω hω.1 ξ).1, (Q.cocycles_on_event ω hω.1 ξ).2.1⟩⟩
  let faceUpper : RecoveringCocycle ω :=
    ⟨B⁺[P, ξ] ω, (Q.cocycles_on_event ω hω.1 ξ).2.2⟩
  let witnesses : List (RecoveringCocycle ω × {p // p ∈ marked}) :=
    selected.toList.map (fun p => ((witness p).field, p))
  have hComparable : ∀ p ∈ witnesses, ∀ q ∈ witnesses,
      cocycleSoutheastLE p.1.val q.1.val ∨ cocycleSoutheastLE q.1.val p.1.val := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
    have hpFibre : p' ∈ selected := Finset.mem_toList.mp hp'
    have hqFibre : q' ∈ selected := Finset.mem_toList.mp hq'
    have hpFace := hSameFace p' hpFibre
    have hqFace := hSameFace q' hqFibre
    have hpDir := (witness p').face_directed
    have hqDir := (witness q').face_directed
    change GeodesicGeometry.IsDirectedInto (witness p').ray.val
      (Subtype.val '' gFace g (witness p').direction) at hpDir
    change GeodesicGeometry.IsDirectedInto (witness q').ray.val
      (Subtype.val '' gFace g (witness q').direction) at hqDir
    rw [hpFace] at hpDir
    rw [hqFace] at hqDir
    have hOrder := Proof.geodesic_busemann_total_order μ hμ hneg hpos g hShape env
      ξ (witness p').ray (witness q').ray hpDir hqDir
    rcases hOrder with hOrder | hOrder
    · left
      simpa only [(Proof.geodesicBusemannVersion_eq μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
        env (witness p').ray).symm.trans (witness p').version_eq_field,
        (Proof.geodesicBusemannVersion_eq μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
        env (witness q').ray).symm.trans (witness q').version_eq_field] using hOrder
    · right
      simpa only [(Proof.geodesicBusemannVersion_eq μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
        env (witness p').ray).symm.trans (witness p').version_eq_field,
        (Proof.geodesicBusemannVersion_eq μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
        env (witness q').ray).symm.trans (witness q').version_eq_field] using hOrder
  have hLowerWitness : ∀ p ∈ witnesses,
      cocycleSoutheastLE faceLower.val p.1.val := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
    have hpFibre : p' ∈ selected := Finset.mem_toList.mp hp'
    let πσ := ((witness p').ray).val
    let u := πσ 0
    have hDir : IsFaceDirected g ξ πσ := by
      simpa only [IsFaceDirected, ← hSameFace p' hpFibre] using
        (witness p').face_directed
    have hSandwich := Q.sandwich_on_event ω hω.1 ξ
      u πσ
      ((witness p').ray).property.1 hDir
    have hLowerSandwich : cocycleSoutheastLE
        (B⁻[P, ξ] ω) (geodesicBusemannVersion ω πσ) := by
      change cocycleSoutheastLE (Q.minus ξ ω) _
      exact hSandwich.1
    simpa only [faceLower, πσ, (witness p').version_eq_field] using hLowerSandwich
  have hUpperWitness : ∀ p ∈ witnesses,
      cocycleSoutheastLE p.1.val faceUpper.val := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
    have hpFibre : p' ∈ selected := Finset.mem_toList.mp hp'
    let πσ := ((witness p').ray).val
    let u := πσ 0
    have hDir : IsFaceDirected g ξ πσ := by
      simpa only [IsFaceDirected, ← hSameFace p' hpFibre] using
        (witness p').face_directed
    have hSandwich := Q.sandwich_on_event ω hω.1 ξ
      u πσ
      ((witness p').ray).property.1 hDir
    have hUpperSandwich : cocycleSoutheastLE
        (geodesicBusemannVersion ω πσ) (B⁺[P, ξ] ω) := by
      change cocycleSoutheastLE _ (Q.plus ξ ω)
      exact hSandwich.2
    simpa only [faceUpper, πσ, (witness p').version_eq_field] using hUpperSandwich
  have hEndpoints := (Q.ordered_on_event ω hω.1 ξ).1
  obtain ⟨sorted, hPerm, _, hChain⟩ :=
    exists_ordered_witness_chain faceLower faceUpper witnesses
      hComparable hLowerWitness hUpperWitness hEndpoints
  let middle : List (RecoveringCocycle ω) := sorted.map Prod.fst
  let chain : List (RecoveringCocycle ω) := faceLower :: middle ++ [faceUpper]
  let chainFields : List LatticeField := chain.map Subtype.val
  let m : ℕ := sorted.length + 1
  let B : ℕ → RecoveringCocycle ω := fun i =>
    if hi : i < chain.length then chain.get ⟨i, hi⟩ else faceUpper
  have hChainFields : List.Pairwise cocycleSoutheastLE chainFields := by
    simpa only [chainFields, chain, middle, List.map_cons, List.map_append,
      List.map_singleton, List.map_nil, List.map_map, Function.comp_def] using hChain
  have hChainLength : chain.length = m + 1 := by simp [chain, middle, m]
  have hBound (i : ℕ) (hi : i ≤ m) : i < chain.length := by
    rw [hChainLength]
    omega
  have hFinBound (i : ℕ) (hi : i ≤ m) : i < chainFields.length := by
    simp only [chainFields, List.length_map]
    exact hBound i hi
  have hBField (i : ℕ) (hi : i ≤ m) :
      (B i).val = chainFields.get ⟨i, hFinBound i hi⟩ := by
    simp [B, hBound i hi, chainFields]
  have hBOrder : ∀ i j, i ≤ j → j ≤ m →
      cocycleSoutheastLE (B i).val (B j).val := by
    intro i j hij hj
    by_cases hEq : i = j
    · subst j
      exact cocycleSoutheastLE_refl (B i).val
    · have hlt : i < j := lt_of_le_of_ne hij hEq
      let a : Fin chainFields.length := ⟨i, hFinBound i (le_trans hij hj)⟩
      let b : Fin chainFields.length := ⟨j, hFinBound j hj⟩
      have hab : a < b := by
        apply Fin.lt_def.mpr
        exact hlt
      have hPair := hChainFields.rel_get_of_lt (a := a) (b := b) hab
      rw [hBField i (le_trans hij hj), hBField j hj]
      exact hPair
  have hBZero : B 0 = faceLower := by simp [B, chain]
  have hBEnd : B m = faceUpper := by
    simp [B, chain, middle, m]
  have hBMiddle (j : Fin middle.length) : B (j.val + 1) = middle.get j := by
    have hjSort : j.val < sorted.length := by simpa [middle] using j.isLt
    have hjLe : j.val + 1 ≤ m := by dsimp [m]; omega
    have hj : j.val + 1 < chain.length := hBound (j.val + 1) hjLe
    have hget : chain.get ⟨j.val + 1, hj⟩ = middle.get j := by
      simp only [chain]
      change (middle ++ [faceUpper])[j.val] = middle[j.val]
      rw [List.getElem_append_left j.isLt]
    simpa [B, hj] using hget
  -- Each finite face fiber maps injectively to its marked lattice sites.
  let selectedSites : Finset Lattice := (selected).image Subtype.val
  have hSiteMapInj : Function.Injective
      (fun p : {p // p ∈ marked} => p.val) := by
    intro p q hpq
    exact Subtype.ext hpq
  have hSelectedCard : selectedSites.card = (selected).card := by
    dsimp only [selectedSites]
    rw [Finset.card_image_of_injective _ hSiteMapInj]
  have hSelectedBox : selectedSites ⊆ positiveBox n := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact hMarkedBox p.property
  -- The sorted list retains the particular Jacobian witness at each selected site.
  have hJacobianWitness : ∀ z ∈ selectedSites,
      ∃ l, l ≤ m ∧
        (δ : ℝ) < J[(B 0).val,(B l).val,(B m).val] z := by
    intro z hz
    obtain ⟨p, hp, hsite⟩ := Finset.mem_image.mp hz
    let markedWitness := witness p
    have hOriginal : (markedWitness.field, p) ∈ witnesses := by
      apply List.mem_map.mpr
      exact ⟨p, Finset.mem_toList.mpr hp, rfl⟩
    have hInSorted := hPerm.mem_iff.mp hOriginal
    have hMiddleMem : markedWitness.field ∈ middle :=
      List.mem_map.mpr ⟨(markedWitness.field, p), hInSorted, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hMiddleMem
    have hjSort : j.val < sorted.length := by simpa [middle] using j.isLt
    have hBIndex : B (j.val + 1) = markedWitness.field := by
      rw [hBMiddle j, hj]
    have hjBound : j.val + 1 ≤ m := by
      dsimp [m]
      exact Nat.succ_le_succ (Nat.le_of_lt hjSort)
    have hJ := markedWitness.lt_jacobian
    have hBranch :
        B⁻[P, markedWitness.direction] ω = B⁻[P, ξ] ω ∧
        B⁺[P, markedWitness.direction] ω = B⁺[P, ξ] ω := hBranchEq p hp
    rw [hBranch.1, hBranch.2] at hJ
    change (δ : ℝ) <
      J[faceLower.val,markedWitness.field.val,faceUpper.val] p.val at hJ
    rw [← hBZero, ← hBIndex, ← hBEnd, hsite] at hJ
    exact ⟨j.val + 1, hjBound, hJ⟩
  have hFaceCount : (δ : ℝ) * ((selected).card : ℝ) ≤
      cocycleSpan faceLower.val faceUpper.val n ^ 2 := by
    have hCount := one_face_count m n δ B hBOrder selectedSites
      hSelectedBox hJacobianWitness
    rw [hSelectedCard] at hCount
    simpa only [hBZero, hBEnd] using hCount
  exact hFaceCount

open scoped Classical in
/-- The deterministic count of marked vertices in a finite box, equation `eq:count`. -/
theorem mul_card_marked_le_cocycleSpan_sq
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4) (g : DifferentiableShape)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (hShape : IsShapeFunction μ g.val) (D : Set Direction)
    (ζ₁ ζ₂ : Direction)
    (hζ : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂))
    (δ : ℚ) (ω : WeightEnvironment)
    (hω : ω ∈ signEqualityEvent Q.toDirectionIndexedBusemannProcess D)
    (n : ℕ) :
    (δ : ℝ) *
        (((Finset.range n).product (Finset.range n)).filter
          (fun p => ω ∈ markedEvent Q.toDirectionIndexedBusemannProcess D
            ζ₁ ζ₂ δ (markedBoxPoint p))).card ≤
      cocycleSpan (B⁻[Q.toDirectionIndexedBusemannProcess, ζ₁] ω)
        (B⁺[Q.toDirectionIndexedBusemannProcess, ζ₂] ω) n ^ 2 := by
  classical
  let P := Q.toDirectionIndexedBusemannProcess
  let marked : Finset Lattice := markedSites P D ζ₁ ζ₂ δ ω n
  let lower : RecoveringCocycle ω :=
    ⟨B⁻[P, ζ₁] ω,
      ⟨(Q.cocycles_on_event ω hω.1 ζ₁).1,
        (Q.cocycles_on_event ω hω.1 ζ₁).2.1⟩⟩
  let upper : RecoveringCocycle ω :=
    ⟨B⁺[P, ζ₂] ω, (Q.cocycles_on_event ω hω.1 ζ₂).2.2⟩
  -- Each face has endpoints, and distinct faces are strictly separated.
  obtain ⟨left, right, hFace, hSeparate, hTilt⟩ :=
    Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
  have hDirectionOrder := direction_coordinate_lt_of_tilt g left right hFace hTilt
  -- Choose one actual marked witness at each marked site, retaining its ray and A_π field.
  let witness : ∀ p : {p // p ∈ marked},
      MarkedBoxWitness μ hμ hneg hpos g Q hShape D ζ₁ ζ₂ δ ω hω p.val := fun p =>
    Classical.choice (markedBoxWitness_of_mem μ hμ hneg hpos g Q hShape D
      ζ₁ ζ₂ δ ω hω p.val (mem_markedSites_iff P D ζ₁ ζ₂ δ ω n p.val |>.mp p.property).2)
  let key := fun p : {p // p ∈ marked} =>
    (left (witness p).direction).val.1
  let keys := marked.attach.image key
  have hRepExists (s : {s // s ∈ keys}) :
      ∃ p : {p // p ∈ marked}, key p = s.val := by
    obtain ⟨p, _, hkey⟩ := Finset.mem_image.mp s.property
    exact ⟨p, hkey⟩
  let representative (s : {s // s ∈ keys}) : {p // p ∈ marked} :=
    Classical.choose (hRepExists s)
  have hRepresentative (s : {s // s ∈ keys}) :
      key (representative s) = s.val := Classical.choose_spec (hRepExists s)
  let direction (s : {s // s ∈ keys}) : Direction :=
    (witness (representative s)).direction
  let faceLower (s : {s // s ∈ keys}) : RecoveringCocycle ω :=
    ⟨B⁻[P, direction s] ω,
      ⟨(Q.cocycles_on_event ω hω.1 (direction s)).1,
        (Q.cocycles_on_event ω hω.1 (direction s)).2.1⟩⟩
  let faceUpper (s : {s // s ∈ keys}) : RecoveringCocycle ω :=
    ⟨B⁺[P, direction s] ω, (Q.cocycles_on_event ω hω.1 (direction s)).2.2⟩
  let fibre (s : {s // s ∈ keys}) : Finset {p // p ∈ marked} :=
    marked.attach.filter (fun p => key p = s.val)
  have hSameFace (s : {s // s ∈ keys})
      (p : {p // p ∈ marked}) (hp : p ∈ fibre s) :
      gFace g (witness p).direction = gFace g (direction s) := by
    have hKeyp : key p = s.val := (Finset.mem_filter.mp hp).2
    have hKeysEqual : key p = key (representative s) :=
      hKeyp.trans (hRepresentative s).symm
    exact gFace_left_eq_implies_eq g left right hFace hSeparate
      (witness p).direction (direction s) (by
        simpa only [key, direction] using hKeysEqual)
  have hDirectionInFace (s : {s // s ∈ keys})
      (p : {p // p ∈ marked}) (hp : p ∈ fibre s) :
      direction s ∈ gFace g (witness p).direction := by
    rw [hSameFace s p hp]
    simp [gFace]
  have hBranchEq (s : {s // s ∈ keys})
      (p : {p // p ∈ marked}) (hp : p ∈ fibre s) :
      B⁻[P, (witness p).direction] ω = B⁻[P, direction s] ω ∧
      B⁺[P, (witness p).direction] ω = B⁺[P, direction s] ω := by
    exact Q.constant_on_face ω hω.1 (witness p).direction (direction s)
      (hDirectionInFace s p hp)
  have hOrderAtEndpoints : cocycleSoutheastLE lower.val upper.val := by
    have hζCoord := hDirectionOrder ζ₁ ζ₂ hζ
    have hFirst := (Q.ordered_on_event ω hω.1 ζ₁).1
    have hAcross := (Q.ordered_on_event ω hω.1 ζ₁).2 ζ₂ hζCoord
    have hLast := (Q.ordered_on_event ω hω.1 ζ₂).1
    exact cocycleSoutheastLE_trans (cocycleSoutheastLE_trans hFirst hAcross) hLast
  have hStartFaces : ∀ s ∈ keys.attach,
      cocycleSoutheastLE lower.val (faceLower s).val := by
    intro s _
    have hBefore := (witness (representative s)).before
    have hCoord := hDirectionOrder ζ₁ (direction s) hBefore
    have hFirst := (Q.ordered_on_event ω hω.1 ζ₁).1
    have hAcross := (Q.ordered_on_event ω hω.1 ζ₁).2 (direction s) hCoord
    exact cocycleSoutheastLE_trans hFirst hAcross
  have hWithinFaces : ∀ s ∈ keys.attach,
      cocycleSoutheastLE (faceLower s).val (faceUpper s).val := by
    intro s _
    exact (Q.ordered_on_event ω hω.1 (direction s)).1
  have hEndFaces : ∀ s ∈ keys.attach,
      cocycleSoutheastLE (faceUpper s).val upper.val := by
    intro s _
    have hAfter := (witness (representative s)).after
    have hCoord := hDirectionOrder (direction s) ζ₂ hAfter
    have hAcross := (Q.ordered_on_event ω hω.1 (direction s)).2 ζ₂ hCoord
    have hLast := (Q.ordered_on_event ω hω.1 ζ₂).1
    exact cocycleSoutheastLE_trans hAcross hLast
  have hCrossFaces : ∀ s ∈ keys.attach, ∀ t ∈ keys.attach, s.val < t.val →
      cocycleSoutheastLE (faceUpper s).val (faceLower t).val := by
    intro s _ t _ hst
    have hLeftLt := gFace_right_lt_left_of_left_lt g left right hFace hSeparate
      (direction s) (direction t) (by
        have hKeys : key (representative s) < key (representative t) := by
          simpa only [hRepresentative s, hRepresentative t] using hst
        simpa only [key, direction] using hKeys)
    have hCoord : (direction s).val.1 < (direction t).val.1 := by
      calc
        (direction s).val.1 ≤ (right (direction s)).val.1 := (hFace (direction s)).2.2.2
        _ < (left (direction t)).val.1 := hLeftLt
        _ ≤ (direction t).val.1 := (hFace (direction t)).2.2.1
    exact (Q.ordered_on_event ω hω.1 (direction s)).2 (direction t) hCoord
  have hMarkedBox : marked ⊆ positiveBox n := by
    intro p hp
    exact (mem_markedSites_iff P D ζ₁ ζ₂ δ ω n p).mp hp |>.1
  have hFibreBound (s : {s // s ∈ keys}) :
      (δ : ℝ) * ((fibre s).card : ℝ) ≤
        cocycleSpan (faceLower s).val (faceUpper s).val n ^ 2 :=
    count_marked_fibre μ hμ hneg hpos g Q hShape D ζ₁ ζ₂ δ ω hω n marked hMarkedBox
      witness (fibre s) (direction s) (hSameFace s) (hBranchEq s)
  -- Distinct faces form an ordered chain, so their squared spans sum to at most the square of the
  -- full bracket span.
  have hCardFiber : marked.card =
      ∑ s ∈ keys.attach, (fibre s).card := by
    let toKey : {p // p ∈ marked} → {s // s ∈ keys} := fun p =>
      ⟨key p, Finset.mem_image_of_mem key (Finset.mem_attach marked p)⟩
    have hMap : Set.MapsTo toKey marked.attach keys.attach := by
      intro p _
      exact Finset.mem_attach _ _
    have hFibres := Finset.card_eq_sum_card_fiberwise
      (f := toKey) (s := marked.attach) (t := keys.attach) hMap
    have hFibreEq (s : {s // s ∈ keys}) :
        {p ∈ marked.attach | toKey p = s} = fibre s := by
      ext p
      simp [toKey, fibre, Subtype.ext_iff]
    calc
      marked.card = marked.attach.card := by simp
      _ = ∑ s ∈ keys.attach, (fibre s).card := by
        simpa only [hFibreEq] using hFibres
  have hCardReal : (marked.card : ℝ) =
      ∑ s ∈ keys.attach, ((fibre s).card : ℝ) := by exact_mod_cast hCardFiber
  have hMarkedCard : marked.card =
      ((positiveBoxIndices n).filter fun p =>
        ω ∈ markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)).card := by
    simpa only [marked] using
      (markedSites_card_eq_filtered_index_card P D ζ₁ ζ₂ δ ω n)
  have hMarkedCardReal :
      ((((Finset.range n).product (Finset.range n)).filter
        (fun p => ω ∈ markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p))).card : ℝ) =
        (marked.card : ℝ) := by
    exact_mod_cast hMarkedCard.symm
  have hSpanSum := sum_face_spans_le n keys.attach faceLower faceUpper lower upper
    hOrderAtEndpoints hStartFaces hWithinFaces hEndFaces hCrossFaces
  have hFaceNonneg (s : {s // s ∈ keys}) :
      0 ≤ cocycleSpan (faceLower s).val (faceUpper s).val n :=
    cocycleSpan_nonneg (faceLower s).val (faceUpper s).val
      (faceLower s).property.1 (faceUpper s).property.1
      (hWithinFaces s (Finset.mem_attach keys s)) n
  have hTotalNonneg : 0 ≤ cocycleSpan lower.val upper.val n :=
    cocycleSpan_nonneg lower.val upper.val lower.property.1 upper.property.1 hOrderAtEndpoints n
  have hSumNonneg : 0 ≤
      ∑ s ∈ keys.attach, cocycleSpan (faceLower s).val (faceUpper s).val n :=
    Finset.sum_nonneg fun s _ => hFaceNonneg s
  rw [hMarkedCardReal]
  calc
    (δ : ℝ) * (marked.card : ℝ) =
        ∑ s ∈ keys.attach, (δ : ℝ) * ((fibre s).card : ℝ) := by
          rw [hCardReal, Finset.mul_sum]
    _ ≤ ∑ s ∈ keys.attach,
        cocycleSpan (faceLower s).val (faceUpper s).val n ^ 2 :=
          Finset.sum_le_sum fun s _ => hFibreBound s
    _ ≤ (∑ s ∈ keys.attach,
        cocycleSpan (faceLower s).val (faceUpper s).val n) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun s _ => hFaceNonneg s)
    _ ≤ cocycleSpan lower.val upper.val n ^ 2 := by nlinarith [hSpanSum, hSumNonneg, hTotalNonneg]
    _ = cocycleSpan (B⁻[P, ζ₁] ω) (B⁺[P, ζ₂] ω) n ^ 2 := by
      simp [lower, upper]

end LPP.NoThreeGeodesics
