/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ComplementProfiles
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramLeftStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramRightStep

/-! # Actual complement diagrams and budgets throughout an observer profile -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The constructed initial complementary observer retains actual Type-2
diagram provenance at every subset corner. Each active face preserves that
provenance on the prescribed observer and root, so both strict complement
budgets hold throughout the profile. -/
theorem rank_certification_complement_profile_diagrams (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots) (j : Fin N)
    (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (observerOcc : Finset (Fin N) → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoots : Finset (Fin N) → FreeGroup (Fin m))
    (observerLeft observerRight : Finset (Fin N) → List (Fin m × Bool))
    (hobserver : ∀ T ⊆ Finset.univ.erase j, RankTurnObserverHypotheses m n r E
      (Finset.univ \ insert j T) (lengths j) core coreRoot
      (words (insert j T)) (familyOcc (insert j T)) j
      (observerOcc T) (observerRoots T) (observerLeft T) (observerRight T))
    (htransport : ∀ T ⊆ Finset.univ.erase j, ∀ i ∈ (Finset.univ.erase j) \ T,
      RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
        (words (insert j (insert i T))) (observerOcc T) (observerRoots T)
        core (observerLeft T) (observerRight T)
        (observerOcc (insert i T)) (observerRoots (insert i T))
        (observerLeft (insert i T)) (observerRight (insert i T)))
    (hinitial : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (familyOcc ∅ j).1
        ((familyRoots ∅ j ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1).toWord
        (words {j}) p d₁ d₂ d₃ e (observerRoots ∅) middle tail (observerOcc ∅)
        (familyRoots ∅ j).toWord.length) :
    ∀ T ⊆ Finset.univ.erase j,
      ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n r (familyOcc T j).1
          ((familyRoots T j ^ n)⁻¹ * FreeGroup.mk (familyOcc T j).2.1).toWord
          (words (insert j T)) p d₁ d₂ d₃ e (observerRoots T) middle tail (observerOcc T)
              (lengths j) ∧
        (n - 30) * lengths j < (familyOcc T j).2.1.length + (observerOcc T).2.1.length ∧
        (familyOcc T j).2.1.length + (observerOcc T).2.1.length < (n + 30) * lengths j := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro hsub
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiagram⟩ := hinitial
    have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
      simp only [Finset.sdiff_empty, Finset.mem_univ]
    have hstage := hCert.stage ∅
    have hd : (familyRoots ∅ j).toWord.length = lengths j :=
      hDiagram.period_length.symm.trans (hobserver ∅ hsub).period_length
    obtain ⟨K, hperiod⟩ := hstage.fractional j hj
    have hB : words {j} = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (familyOcc ∅ j).1 * (familyRoots ∅ j ^ n)⁻¹ *
          FreeGroup.mk (familyOcc ∅ j).2.1 * FreeGroup.mk (familyOcc ∅ j).2.2) := by
      simpa only [Finset.insert_empty] using (hCert.face ∅ j hj).2.1
    have hbudgets := rank_complement_diagram_budgets m n hm hn hbound r hr hprev
      (words ∅) (words {j}) (familyRoots ∅ j) hstage.canonical (hstage.relator j hj)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 K
      (hstage.maximal j hj) hperiod (hstage.sixteen_periods hj)
      (hstage.upper_le_n_sub_fortysix hj) hB p d₁ d₂ d₃ e (observerRoots ∅)
      middle tail (observerOcc ∅) hDiagram
    refine ⟨p, d₁, d₂, d₃, e, middle, tail, ?_, ?_, ?_⟩
    · simpa only [hd, Finset.insert_empty] using hDiagram
    · simpa only [hd] using hbudgets.1
    · simpa only [hd] using hbudgets.2
  | @insert i T hinot ih =>
    intro hsub
    have hT : T ⊆ Finset.univ.erase j := fun k hk =>
      hsub (Finset.mem_insert.mpr (Or.inr hk))
    have hiErase : i ∈ Finset.univ.erase j := hsub (Finset.mem_insert_self i T)
    have hne : j ≠ i := (Finset.ne_of_mem_erase hiErase).symm
    have hi : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hinot⟩
    have hj : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, fun hjT => Finset.notMem_erase j Finset.univ (hT hjT)⟩
    have hjAfter : j ∈ (Finset.univ \ T).erase i := Finset.mem_erase.mpr ⟨hne, hj⟩
    have hjAfter' : j ∈ Finset.univ \ insert i T := by
      simpa only [Finset.sdiff_insert] using hjAfter
    have hiProfile : i ∈ (Finset.univ.erase j) \ T :=
      Finset.mem_sdiff.mpr ⟨hiErase, hinot⟩
    have hstage := hCert.stage T
    have hnew := hCert.stage (insert i T)
    have hd : (familyRoots T j).toWord.length = lengths j := hstage.period_length j hj
    have hdnew : (familyRoots (insert i T) j).toWord.length = lengths j :=
      hnew.period_length j hjAfter'
    obtain ⟨K, hperiod⟩ := hstage.fractional j hj
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiagram, _, _⟩ := ih hT
    have htarget := (hCert.face T i hi).2.2 j hjAfter
    have hB := (hCert.face T j hj).2.1
    have hD := (hCert.face (insert i T) j hjAfter').2.1
    have hnewLo : 16 * (familyRoots T j).toWord.length ≤ (familyOcc (insert i T) j).2.1.length := by
      simpa only [hd, hdnew] using hnew.sixteen_periods hjAfter'
    have hnewHi : (familyOcc (insert i T) j).2.1.length ≤
        (n - 46) * (familyRoots T j).toWord.length := by
      simpa only [hd, hdnew] using hnew.upper_le_n_sub_fortysix hjAfter'
    rcases lt_trichotomy i j with hij | heq | hji
    · simpa only [hd] using
        exists_rank_complement_diagram_after_left_turn m n hm hn hbound r hr hprev hij
          (words T) (words (insert j T)) (words (insert i T)) (words (insert j (insert i T)))
          (familyRoots T j) hstage.canonical hnew.canonical (hstage.relator j hj)
          (familyOcc T j).1 (familyOcc T j).2.1 (familyOcc T j).2.2 K
          (hstage.maximal j hj) hperiod (hstage.sixteen_periods hj)
              (hstage.upper_le_n_sub_fortysix hj) hB
          (cores j) (familyLeft T j) (familyRight T j) (hstage.core_decomposition j hj)
          (by simpa only [hd] using hstage.core_long j hj)
          (familyOcc (insert i T) j) (familyRoots (insert i T) j)
          (familyLeft (insert i T) j) (familyRight (insert i T) j)
          (by simpa only [hd] using htarget) hnewLo hnewHi hD
          p d₁ d₂ d₃ e (observerRoots T) middle tail (observerOcc T)
          (by simpa only [hd] using hDiagram)
          core (observerLeft T) (observerRight T)
          (observerOcc (insert i T)) (observerRoots (insert i T))
          (observerLeft (insert i T)) (observerRight (insert i T))
          (by simpa only [hd] using htransport T hT i hiProfile)
    · exact False.elim (hne heq.symm)
    · simpa only [hd] using
        exists_rank_complement_diagram_after_right_turn m n hm hn hbound r hr hprev hji
          (words T) (words (insert j T)) (words (insert i T)) (words (insert j (insert i T)))
          (familyRoots T j) hstage.canonical hnew.canonical (hstage.relator j hj)
          (familyOcc T j).1 (familyOcc T j).2.1 (familyOcc T j).2.2 K
          (hstage.maximal j hj) hperiod (hstage.sixteen_periods hj)
              (hstage.upper_le_n_sub_fortysix hj) hB
          (cores j) (familyLeft T j) (familyRight T j) (hstage.core_decomposition j hj)
          (by simpa only [hd] using hstage.core_long j hj)
          (familyOcc (insert i T) j) (familyRoots (insert i T) j)
          (familyLeft (insert i T) j) (familyRight (insert i T) j)
          (by simpa only [hd] using htarget) hnewLo hnewHi hD
          p d₁ d₂ d₃ e (observerRoots T) middle tail (observerOcc T)
          (by simpa only [hd] using hDiagram)
          core (observerLeft T) (observerRight T)
          (observerOcc (insert i T)) (observerRoots (insert i T))
          (observerLeft (insert i T)) (observerRight (insert i T))
          (by simpa only [hd] using htransport T hT i hiProfile)

end BurnsideX.Proof
