/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # The protected outside pieces of the first and last processed labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include h

/-- The first processed label retains its singleton outside left context. -/
theorem RankCertificationSignedFamilyHypotheses.left_context_eq_singleton_of_first_processed
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmin : ∀ k ∈ T, i ≤ k) :
    (signedOcc T i).1 = (signedOcc {i} i).1 := by
  have haux (S : Finset (Fin N)) : i ∉ S → (∀ k ∈ S, i < k) →
      (signedOcc (insert i S) i).1 = (signedOcc {i} i).1 := by
    induction S using Finset.induction_on with
    | empty => intro _ _; rfl
    | @insert k S hk ih =>
      intro hiS hS
      have hik := hS k (Finset.mem_insert_self k S)
      have hkU : k ∉ insert i S := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with hki | hkS
        · exact (ne_of_gt hik) hki
        · exact hk hkS
      have hface := h.face (insert i S) k hkU i (ne_of_lt hik)
      rw [Finset.insert_comm i k S, (hface.before_context hik).1]
      exact ih (fun hi => hiS (Finset.mem_insert_of_mem hi))
        (fun j hj => hS j (Finset.mem_insert_of_mem hj))
  have hS : ∀ k ∈ T.erase i, i < k := by
    intro k hk
    exact lt_of_le_of_ne (hmin k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk).symm
  simpa only [Finset.insert_erase hi] using haux (T.erase i) (Finset.notMem_erase i T) hS

/-- The last processed label retains its singleton outside right context. -/
theorem RankCertificationSignedFamilyHypotheses.right_context_eq_singleton_of_last_processed
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmax : ∀ k ∈ T, k ≤ i) :
    (signedOcc T i).2.2 = (signedOcc {i} i).2.2 := by
  have haux (S : Finset (Fin N)) : i ∉ S → (∀ k ∈ S, k < i) →
      (signedOcc (insert i S) i).2.2 = (signedOcc {i} i).2.2 := by
    induction S using Finset.induction_on with
    | empty => intro _ _; rfl
    | @insert k S hk ih =>
      intro hiS hS
      have hki := hS k (Finset.mem_insert_self k S)
      have hkU : k ∉ insert i S := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hkS
        · exact (ne_of_lt hki) heq
        · exact hk hkS
      have hface := h.face (insert i S) k hkU i (ne_of_gt hki)
      rw [Finset.insert_comm i k S, (hface.after_context hki).1]
      exact ih (fun hi => hiS (Finset.mem_insert_of_mem hi))
        (fun j hj => hS j (Finset.mem_insert_of_mem hj))
  have hS : ∀ k ∈ T.erase i, k < i := by
    intro k hk
    exact lt_of_le_of_ne (hmax k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  simpa only [Finset.insert_erase hi] using haux (T.erase i) (Finset.notMem_erase i T) hS

/-- All other processed labels lie to the right, so every face preserves
the first label's left context, left reserve and fixed processed core. -/
theorem RankCertificationSignedFamilyHypotheses.prefix_through_processed_core_eq_singleton
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmin : ∀ k ∈ T, i ≤ k) :
    (signedOcc T i).1 ++ signedLeft T i ++ sideCores i true =
      (signedOcc {i} i).1 ++ signedLeft {i} i ++ sideCores i true := by
  have haux (S : Finset (Fin N)) : i ∉ S → (∀ k ∈ S, i < k) →
      (signedOcc (insert i S) i).1 ++ signedLeft (insert i S) i ++ sideCores i true =
        (signedOcc {i} i).1 ++ signedLeft {i} i ++ sideCores i true := by
    induction S using Finset.induction_on with
    | empty => intro _ _; rfl
    | @insert k S hk ih =>
      intro hiS hS
      have hik := hS k (Finset.mem_insert_self k S)
      have hkU : k ∉ insert i S := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with hki | hkS
        · exact (ne_of_gt hik) hki
        · exact hk hkS
      have hface := h.face (insert i S) k hkU i (ne_of_lt hik)
      rw [Finset.insert_comm i k S, (hface.before_context hik).1,
        (hface.before_context hik).2]
      exact ih (fun hi => hiS (Finset.mem_insert_of_mem hi))
        (fun j hj => hS j (Finset.mem_insert_of_mem hj))
  have hS : ∀ k ∈ T.erase i, i < k := by
    intro k hk
    exact lt_of_le_of_ne (hmin k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk).symm
  simpa only [Finset.insert_erase hi] using haux (T.erase i) (Finset.notMem_erase i T) hS

/-- All other processed labels lie to the left, so every face preserves
the last label's fixed processed core, right reserve and right context. -/
theorem RankCertificationSignedFamilyHypotheses.suffix_through_processed_core_eq_singleton
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmax : ∀ k ∈ T, k ≤ i) :
    sideCores i true ++ signedRight T i ++ (signedOcc T i).2.2 =
      sideCores i true ++ signedRight {i} i ++ (signedOcc {i} i).2.2 := by
  have haux (S : Finset (Fin N)) : i ∉ S → (∀ k ∈ S, k < i) →
      sideCores i true ++ signedRight (insert i S) i ++ (signedOcc (insert i S) i).2.2 =
        sideCores i true ++ signedRight {i} i ++ (signedOcc {i} i).2.2 := by
    induction S using Finset.induction_on with
    | empty => intro _ _; rfl
    | @insert k S hk ih =>
      intro hiS hS
      have hki := hS k (Finset.mem_insert_self k S)
      have hkU : k ∉ insert i S := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hkS
        · exact (ne_of_lt hki) heq
        · exact hk hkS
      have hface := h.face (insert i S) k hkU i (ne_of_gt hki)
      rw [Finset.insert_comm i k S, (hface.after_context hki).1,
        (hface.after_context hki).2]
      exact ih (fun hi => hiS (Finset.mem_insert_of_mem hi))
        (fun j hj => hS j (Finset.mem_insert_of_mem hj))
  have hS : ∀ k ∈ T.erase i, k < i := by
    intro k hk
    exact lt_of_le_of_ne (hmax k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  simpa only [Finset.insert_erase hi] using haux (T.erase i) (Finset.notMem_erase i T) hS

/-- A singleton correcting cut inside this protected prefix persists through
every partial mask in which the same label is first. -/
theorem RankCertificationSignedFamilyHypotheses.prefix_of_first_processed_cut
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmin : ∀ k ∈ T, i ≤ k)
    (P : List (Fin m × Bool))
    (hP : P <+: (signedOcc {i} i).1 ++ signedLeft {i} i ++ sideCores i true) :
    P <+: (words T).toWord := by
  have hword := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side T i).maximal).2.1
  have hbody := h.core_decomposition T i
  rw [ite_eq_left hi] at hbody
  have hpre : (signedOcc T i).1 ++ signedLeft T i ++ sideCores i true <+: (words T).toWord := by
    refine ⟨signedRight T i ++ (signedOcc T i).2.2, ?_⟩
    simpa only [hbody, List.append_assoc] using hword.symm
  rw [h.prefix_through_processed_core_eq_singleton i T hi hmin] at hpre
  exact hP.trans hpre

/-- The symmetric retained suffix persists through every partial mask in
which the same label is last. -/
theorem RankCertificationSignedFamilyHypotheses.suffix_of_last_processed_cut
    (i : Fin N) (T : Finset (Fin N)) (hi : i ∈ T) (hmax : ∀ k ∈ T, k ≤ i)
    (Q : List (Fin m × Bool))
    (hQ : Q <:+ sideCores i true ++ signedRight {i} i ++ (signedOcc {i} i).2.2) :
    Q <:+ (words T).toWord := by
  have hword := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side T i).maximal).2.1
  have hbody := h.core_decomposition T i
  rw [ite_eq_left hi] at hbody
  have hsuf : sideCores i true ++ signedRight T i ++ (signedOcc T i).2.2 <:+ (words T).toWord := by
    refine ⟨(signedOcc T i).1 ++ signedLeft T i, ?_⟩
    simpa only [hbody, List.append_assoc] using hword.symm
  rw [h.suffix_through_processed_core_eq_singleton i T hi hmax] at hsuf
  exact hQ.trans hsuf

end

end BurnsideX.Proof
