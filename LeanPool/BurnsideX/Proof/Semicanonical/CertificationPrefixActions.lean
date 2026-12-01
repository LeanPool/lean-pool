/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCubeRestriction
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.MarkedCubeLeftActions
public import LeanPool.BurnsideX.Proof.Turns.FamilyTransportUniqueness

/-! # Boundary actions are independent of turns on the opposite side

A right face preserves an active mark's actual prefix and aligned root.
Consequently a complete initial subfamily has the same old-quotient left
action before and after an arbitrary supplied right mask.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)

include hFamily in
/-- No active marked prefix or aligned root changes under a mask strictly
to its right. This uses each ACTUAL family face and its retained core. -/
theorem RankCertificationFamilyHypotheses.prefix_and_root_eq_of_right_mask
    (hn : 16 ≤ n) (hr : 0 < r) (T R : Finset (Fin N)) (i : Fin N) (hi : i ∉ T)
    (hRight : ∀ j ∈ R, i < j) :
    (familyOcc (T ∪ R) i).1 = (familyOcc T i).1 ∧ familyRoots (T ∪ R) i = familyRoots T i := by
  classical
  induction R using Finset.induction_on with
  | empty => simp only [Finset.union_empty, and_self]
  | @insert j R hj ih =>
    have hij := hRight j (Finset.mem_insert_self j R)
    have hRestRight : ∀ k ∈ R, i < k := fun k hk => hRight k (Finset.mem_insert_of_mem hk)
    have hRest := ih hRestRight
    rw [Finset.union_insert]
    by_cases hjOld : j ∈ T ∪ R
    · simpa only [Finset.insert_eq_of_mem hjOld] using hRest
    · have hiOld : i ∉ T ∪ R := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hT | hR
        · exact hi hT
        · exact (lt_irrefl i) (hRestRight i hR)
      have hiActive : i ∈ Finset.univ \ (T ∪ R) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiOld⟩
      have hjActive : j ∈ Finset.univ \ (T ∪ R) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjOld⟩
      have hFace := (hFamily.face (T ∪ R) j hjActive).2.2 i
        (Finset.mem_erase.mpr ⟨ne_of_lt hij, hiActive⟩)
      have hStage := hFamily.stage (T ∪ R)
      have hRoot := hFace.root_eq_of_before hn hr hij (hStage.relator i hiActive)
        (hStage.fractional i hiActive) (hStage.core_decomposition i hiActive)
        (hStage.period_length i hiActive) (hStage.core_long i hiActive)
      exact ⟨(hFace.before_context hij).1.trans hRest.1, hRoot.trans hRest.2⟩

include hFamily in
/-- The exact total action of selected initial labels does not depend on
which labels beyond that initial window were already processed. -/
theorem rank_certification_prefix_left_action_independent_of_right_mask
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n (r - 1) triangles)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hn : 16 ≤ n) (hr : 0 < r) (K : ℕ) (hKN : K ≤ N) (R : Finset (Fin N))
    (hRight : ∀ i ∈ R, K ≤ i.val) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
    ∀ S : Finset (Fin K),
      f (words (S.image (Fin.castLE hKN) ∪ R)) * (f (words R))⁻¹ =
        f (words (S.image (Fin.castLE hKN))) * (f A)⁻¹ := by
  classical
  let map : Fin K → Fin N := Fin.castLE hKN
  have hNotRight (i : Fin K) : map i ∉ R := by
    intro hi
    have hRightI := hRight (map i) hi
    have hiBound := i.isLt
    change K ≤ i.val at hRightI
    omega
  have hNew := rank_certification_marked_cube_restrict hSigned map (Fin.strictMono_castLE hKN)
    R hNotRight
  have hOld := rank_certification_marked_cube_restrict hSigned map (Fin.strictMono_castLE hKN)
    ∅ (fun _ => Finset.notMem_empty _)
  simp only [Finset.union_empty] at hOld
  have hMarks (S : Finset (Fin K)) (i : Fin K) (hi : i ∉ S) :
      (signedOcc (S.image map ∪ R) (map i)).1 = (signedOcc (S.image map) (map i)).1 ∧
      signedRoots (S.image map ∪ R) (map i) = signedRoots (S.image map) (map i) := by
    have hiImage : map i ∉ S.image map := by
      intro hmem
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
      exact hi ((Fin.strictMono_castLE hKN).injective hji ▸ hj)
    have hiUnion : map i ∉ S.image map ∪ R := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hiImage, hNotRight i⟩
    have hOldSide := (hSigned.side (S.image map) (map i)).unprocessed hiImage
    have hNewSide := (hSigned.side (S.image map ∪ R) (map i)).unprocessed hiUnion
    rw [hOldSide.1, hOldSide.2, hNewSide.1, hNewSide.2]
    exact hFamily.prefix_and_root_eq_of_right_mask hn hr (S.image map) R (map i) hiImage
      (by intro j hj; have hjBound := hRight j hj; have hiBound := i.isLt; change i.val < j.val;
          omega)
  have hAction := rank_marked_turn_cube_relative_left_action_eq hCore hNew hOld hMarks
  simpa only [map, Finset.image_empty, Finset.empty_union, hFamily.source] using hAction

end

end BurnsideX.Proof
