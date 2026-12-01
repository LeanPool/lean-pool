/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ComplementProfileDiagrams
public import LeanPool.BurnsideX.Proof.Semicanonical.ComplementProfileRecovery
public import LeanPool.BurnsideX.Proof.Turns.ObserverFamilyBounds

/-! # The proved complementary profile used by certification -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- All marked profile data are parameters. The fields combine proved observer
transport, actual complement provenance and quantitative consequences; existence
is supplied below from the preceding rank, without assuming these fields. -/
structure RankCertificationComplementProfileHypotheses (m n r N : ℕ)
    (E : Fin N → Fin N → Prop) [DecidableRel E] (lengths : Fin N → ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (j : Fin N) (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (observerOcc : Finset (Fin N) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoots : Finset (Fin N) → FreeGroup (Fin m))
    (observerLeft observerRight : Finset (Fin N) → List (Fin m × Bool)) : Prop where
  stage : ∀ T ⊆ Finset.univ.erase j, RankTurnObserverHypotheses m n r E
    (Finset.univ \ insert j T) (lengths j) core coreRoot
    (words (insert j T)) (familyOcc (insert j T)) j
    (observerOcc T) (observerRoots T) (observerLeft T) (observerRight T)
  face : ∀ T ⊆ Finset.univ.erase j, ∀ i ∈ (Finset.univ.erase j) \ T,
    RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
      (words (insert j (insert i T))) (observerOcc T) (observerRoots T)
      core (observerLeft T) (observerRight T)
      (observerOcc (insert i T)) (observerRoots (insert i T))
      (observerLeft (insert i T)) (observerRight (insert i T))
  recovery : ∀ T ⊆ Finset.univ.erase j,
    words T = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (observerOcc T).1 * (observerRoots T ^ n)⁻¹ *
        FreeGroup.mk (observerOcc T).2.1 * FreeGroup.mk (observerOcc T).2.2) ∧
    IsRankTurn n r (words (insert j T)) (words T)
  diagram : ∀ T ⊆ Finset.univ.erase j,
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (familyOcc T j).1
        ((familyRoots T j ^ n)⁻¹ * FreeGroup.mk (familyOcc T j).2.1).toWord
        (words (insert j T)) p d₁ d₂ d₃ e (observerRoots T) middle tail
        (observerOcc T) (lengths j)
  budgets : ∀ T ⊆ Finset.univ.erase j,
    (n - 30) * lengths j < (familyOcc T j).2.1.length + (observerOcc T).2.1.length ∧
    (familyOcc T j).2.1.length + (observerOcc T).2.1.length < (n + 30) * lengths j
  locality : ∀ T ⊆ Finset.univ.erase j,
    (observerOcc T).2.1 = (observerOcc (T.filter (E j))).2.1 ∧
    observerRoots T = observerRoots (T.filter (E j)) ∧
    observerLeft T = observerLeft (T.filter (E j)) ∧
    observerRight T = observerRight (T.filter (E j))
  diameter : ∀ T U, T ⊆ Finset.univ.erase j → U ⊆ Finset.univ.erase j →
    (observerOcc T).2.1.length < (observerOcc U).2.1.length + 62 * lengths j ∧
    (observerOcc U).2.1.length < (observerOcc T).2.1.length + 62 * lengths j

/-- The full complementary profile is constructed from the actual initial
diagram and the preceding-rank turn theory. The record packages proved laws,
including sharp budgets at all corners, for the certification argument. -/
theorem exists_rank_certification_complement_profile_hypotheses (m n : ℕ)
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
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots) (j : Fin N) :
    ∃ core : List (Fin m × Bool), ∃ coreRoot : FreeGroup (Fin m),
    ∃ observerOcc : Finset (Fin N) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ observerRoots : Finset (Fin N) → FreeGroup (Fin m),
    ∃ observerLeft observerRight : Finset (Fin N) → List (Fin m × Bool),
      RankCertificationComplementProfileHypotheses m n r N E lengths words
        familyOcc familyRoots j core coreRoot observerOcc observerRoots observerLeft observerRight
            := by
  classical
  obtain ⟨core, coreRoot, observerOcc, observerRoots, observerLeft, observerRight,
      hinitial, hstage, hface, hdiagram⟩ :=
    exists_rank_certification_complement_profile m n hm hn hbound r hr hprev hCert j
  have hrecovery := rank_certification_complement_profile_recovers
    m n hm hn hbound r hr hprev hCert j core coreRoot
      observerOcc observerRoots observerLeft observerRight hinitial hstage hface
  have hdiagrams := rank_certification_complement_profile_diagrams
    m n hm hn hbound r hr hprev hCert j core coreRoot
      observerOcc observerRoots observerLeft observerRight hstage hface hdiagram
  have hrebased : ∀ T ⊆ Finset.univ.erase j, ∀ i ∈ (Finset.univ.erase j) \ T,
      RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
        ((fun U => words (insert j U)) (insert i T)) (observerOcc T) (observerRoots T)
        core (observerLeft T) (observerRight T)
        (observerOcc (insert i T)) (observerRoots (insert i T))
        (observerLeft (insert i T)) (observerRight (insert i T)) := hface
  have hbase := hCert.stage ∅
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hdpos : 0 < lengths j := by
    rw [← hbase.period_length j hj]
    exact List.length_pos_iff.mpr (fun heq =>
      (root_properties_of_pow_mem_relators n r (by omega) hr (familyRoots ∅ j)
        (hbase.relator j hj)).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp heq))
  refine ⟨core, coreRoot, observerOcc, observerRoots, observerLeft, observerRight, {
    stage := hstage
    face := hface
    recovery := hrecovery
    diagram := ?_
    budgets := ?_
    locality := ?_
    diameter := ?_ }⟩
  · intro T hT
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hD, _, _⟩ := hdiagrams T hT
    exact ⟨p, d₁, d₂, d₃, e, middle, tail, hD⟩
  · intro T hT
    obtain ⟨_, _, _, _, _, _, _, _, hlo, hhi⟩ := hdiagrams T hT
    exact ⟨hlo, hhi⟩
  · intro T hT
    exact observer_family_side_locality (Finset.univ.erase j) j (lengths j) core
      (fun U => words (insert j U)) observerOcc observerRoots observerLeft observerRight
      hrebased (fun i k hik => (hCert.graph k i).mpr
        ((hCert.graph i k).mp hik).symm) T hT
  · intro T U hT hU
    exact observer_family_side_diameter (Finset.univ.erase j) j (lengths j) core
      (fun V => words (insert j V)) observerOcc observerRoots observerLeft observerRight
      hrebased hCert.graph hdpos T U hT hU

end BurnsideX.Proof
