/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface
public import LeanPool.BurnsideX.Proof.Turns.InversePeriodPhase
public import LeanPool.BurnsideX.Proof.Turns.IsolationInversion
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Inverting an active marked family and its exact degree bounds -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reflect every active mark, reverse the label order and use the aligned
inverse period at its old endpoint. Isolation, reserves and the exact active
neighbour counts are preserved. No global rank construction is used. -/
theorem rank_turn_family_inv {m n r N : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {E : Fin N → Fin N → Prop} [DecidableRel E] {S : Finset (Fin N)}
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)} {A : FreeGroup (Fin m)}
    {occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Fin N → FreeGroup (Fin m)}
    {leftCaps rightCaps : Fin N → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps
        rightCaps) :
    let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
      (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    RankTurnFamilyHypotheses m n r (fun i j : Fin N => E i.rev j.rev) (S.image Fin.rev)
      (fun j => lengths j.rev) (fun j => FreeGroup.invRev (cores j.rev))
      (fun j => inverseRoot (cores j.rev) (coreRoots j.rev)) A⁻¹
      (fun j => inverseOcc (occ j.rev))
      (fun j => inverseRoot (occ j.rev).2.1 (roots j.rev))
      (fun j => FreeGroup.invRev (rightCaps j.rev))
      (fun j => FreeGroup.invRev (leftCaps j.rev)) := by
  classical
  dsimp only
  have hmem (j : Fin N) : j ∈ S.image Fin.rev ↔ j.rev ∈ S := by
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simpa only [Fin.rev_rev] using hi
    · intro hj
      exact Finset.mem_image.mpr ⟨j.rev, hj, Fin.rev_rev j⟩
  have hfilter (j : Fin N) :
      ((S.image Fin.rev).filter (fun i => E j.rev i.rev)).image Fin.rev = S.filter (E j.rev) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hkS, hkE⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨(hmem k).mp hkS, hkE⟩
    · intro hi
      obtain ⟨hiS, hiE⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_filter.mpr ⟨(hmem i.rev).mpr ?_, ?_⟩,
        Fin.rev_rev i⟩
      · simpa only [Fin.rev_rev] using hiS
      · simpa only [Fin.rev_rev] using hiE
  have hcard (j : Fin N) :
      ((S.image Fin.rev).filter (fun i => E j.rev i.rev)).card = (S.filter (E j.rev)).card := by
    rw [← hfilter j, Finset.card_image_of_injective _ Fin.rev_injective]
  have hproperties (j : Fin N) (hj : j ∈ S.image Fin.rev) :
      let b := (FreeGroup.mk (occ j.rev).2.1)⁻¹ * (roots j.rev)⁻¹ * FreeGroup.mk (occ j.rev).2.1
      b ^ n ∈ relators n r ∧ b.toWord.length = (roots j.rev).toWord.length ∧
        ∃ J : ℕ, FreeGroup.invRev (occ j.rev).2.1 <+: (List.replicate J b.toWord).flatten := by
    obtain ⟨K, hu⟩ := h.fractional j.rev ((hmem j).mp hj)
    have hInv := inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev
      (roots j.rev) (h.relator j.rev ((hmem j).mp hj)) (occ j.rev).2.1 K hu
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.1⟩
  have hcoreProperties (j : Fin N) (hj : j ∈ S.image Fin.rev) :
      let b := (FreeGroup.mk (cores j.rev))⁻¹ * (coreRoots j.rev)⁻¹ * FreeGroup.mk (cores j.rev)
      b ^ n ∈ relators n r ∧ b.toWord.length = (coreRoots j.rev).toWord.length ∧
        ∃ J : ℕ, FreeGroup.invRev (cores j.rev) <+: (List.replicate J b.toWord).flatten := by
    obtain ⟨K, hu⟩ := h.core_fractional j.rev ((hmem j).mp hj)
    have hInv := inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev
      (coreRoots j.rev) (h.core_relator j.rev ((hmem j).mp hj)) (cores j.rev) K hu
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.1⟩
  refine {
    canonical := canonicalWords_inv (hprev (r - 1) le_rfl) A h.canonical
    symmetric := fun i j hij => h.symmetric i.rev j.rev hij
    irrefl := fun i => h.irrefl i.rev
    adjacent := ?_
    degree_bound := ?_
    maximal := by
      intro j hj
      have hmax : IsMaximalRankOccurrence n r A
          (occ j.rev).1 (occ j.rev).2.1 (occ j.rev).2.2 :=
        h.maximal j.rev ((hmem j).mp hj)
      exact hmax.inv m n hm hn hbound r hprev
    relator := fun j hj => (hproperties j hj).1
    fractional := fun j hj => (hproperties j hj).2.2
    period_length := fun j hj => (hproperties j hj).2.1.trans (h.period_length j.rev ((hmem j).mp
        hj))
    ordered := ?_
    separated := ?_
    lower := ?_
    upper := ?_
    core_relator := fun j hj => (hcoreProperties j hj).1
    core_period_length := fun j hj => (hcoreProperties j hj).2.1.trans (h.core_period_length j.rev
        ((hmem j).mp hj))
    core_fractional := fun j hj => (hcoreProperties j hj).2.2
    core_long := ?_
    core_decomposition := ?_
    reserve_left := ?_
    reserve_right := ?_
    inactive := ?_ }
  · intro i hi j hj hij k hk hik hkj
    exact h.adjacent j.rev ((hmem j).mp hj) i.rev ((hmem i).mp hi)
      (h.symmetric i.rev j.rev hij) k.rev ((hmem k).mp hk)
      (Fin.rev_lt_rev.mpr hkj) (Fin.rev_lt_rev.mpr hik)
  · intro j hj
    rw [hcard]
    exact h.degree_bound j.rev ((hmem j).mp hj)
  · intro i hi j hj hij
    have hiS := (hmem i).mp hi
    have hjS := (hmem j).mp hj
    have hstart := h.ordered j.rev hjS i.rev hiS (Fin.rev_lt_rev.mpr hij)
    have hmax : IsMaximalRankOccurrence n r A
        (occ j.rev).1 (occ j.rev).2.1 (occ j.rev).2.2 := h.maximal j.rev hjS
    have hend := hmax.end_lt_of_start_lt A
      (occ j.rev).1 (occ j.rev).2.1 (occ j.rev).2.2
      (occ i.rev).1 (occ i.rev).2.1 (occ i.rev).2.2 (h.maximal i.rev hiS) hstart
    have hwi := congrArg List.length ((isMaximalRankOccurrence_iff n r A
      (occ i.rev).1 (occ i.rev).2.1 (occ i.rev).2.2).mp (h.maximal i.rev hiS)).2.1
    have hwj := congrArg List.length ((isMaximalRankOccurrence_iff n r A
      (occ j.rev).1 (occ j.rev).2.1 (occ j.rev).2.2).mp (h.maximal j.rev hjS)).2.1
    simp only [List.length_append] at hwi hwj
    simp only [FreeGroup.invRev_length]
    omega
  · intro i hi j hj hij hnot
    have hsep : IsRankIsolatedToRight n r A (occ j.rev) (occ i.rev) :=
      h.separated j.rev ((hmem j).mp hj) i.rev ((hmem i).mp hi)
      (Fin.rev_lt_rev.mpr hij) (fun hedge => hnot (h.symmetric j.rev i.rev hedge))
    exact hsep.inv m n hm hn hbound r hr hprev
  · intro j hj
    simpa only [FreeGroup.invRev_length, hcard] using h.lower j.rev ((hmem j).mp hj)
  · intro j hj
    simpa only [FreeGroup.invRev_length, hcard] using h.upper j.rev ((hmem j).mp hj)
  · intro j hj
    simpa only [FreeGroup.invRev_length] using h.core_long j.rev ((hmem j).mp hj)
  · intro j hj
    simpa only [FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev (h.core_decomposition j.rev ((hmem j).mp hj))
  · intro i hi j hj hij hlt
    simpa only [FreeGroup.invRev_length] using h.reserve_right i.rev ((hmem i).mp hi)
      j.rev ((hmem j).mp hj) hij (Fin.rev_lt_rev.mpr hlt)
  · intro i hi j hj hij hlt
    simpa only [FreeGroup.invRev_length] using h.reserve_left i.rev ((hmem i).mp hi)
      j.rev ((hmem j).mp hj) hij (Fin.rev_lt_rev.mpr hlt)
  · intro j hj
    obtain ⟨hocc, hroot, hleft, hright⟩ := h.inactive j.rev (fun hjS => hj ((hmem j).mpr hjS))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hocc]; rfl
    · rw [hocc, hroot]
      change (1 : FreeGroup (Fin m))⁻¹ * 1⁻¹ * 1 = 1
      simp only [inv_one, one_mul]
    · rw [hright]; rfl
    · rw [hleft]; rfl

end BurnsideX.Proof
