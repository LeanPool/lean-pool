/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamily

public import LeanPool.BurnsideX.Proof.Turns.InitialComplementObserver
public import LeanPool.BurnsideX.Proof.Turns.ObserverCoherence

/-! # Coherent complementary observer profiles for certification -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Each original label has a coherent complementary observer over all
subsets of the other labels. The same protected core is retained throughout
the profile. At its target-first corner, turning this actual complementary
occurrence recovers the source word. -/
theorem exists_rank_certification_complement_profile (m n : ℕ)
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
    ∃ observerOcc : Finset (Fin N) → List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool),
    ∃ observerRoots : Finset (Fin N) → FreeGroup (Fin m),
    ∃ observerLeft observerRight : Finset (Fin N) → List (Fin m × Bool),
      A = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (observerOcc ∅).1 * (observerRoots ∅ ^ n)⁻¹ *
          FreeGroup.mk (observerOcc ∅).2.1 * FreeGroup.mk (observerOcc ∅).2.2) ∧
      (∀ T ⊆ Finset.univ.erase j, RankTurnObserverHypotheses m n r E
        (Finset.univ \ insert j T) (lengths j) core coreRoot
        (words (insert j T)) (familyOcc (insert j T)) j
        (observerOcc T) (observerRoots T) (observerLeft T) (observerRight T)) ∧
      (∀ T ⊆ Finset.univ.erase j, ∀ i ∈ (Finset.univ.erase j) \ T,
        RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
          (words (insert j (insert i T))) (observerOcc T) (observerRoots T)
          core (observerLeft T) (observerRight T)
          (observerOcc (insert i T)) (observerRoots (insert i T))
          (observerLeft (insert i T)) (observerRight (insert i T))) ∧
      (∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n r (familyOcc ∅ j).1
          ((familyRoots ∅ j ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1).toWord
          (words {j}) p d₁ d₂ d₃ e (observerRoots ∅) middle tail (observerOcc ∅)
          (familyRoots ∅ j).toWord.length) := by
  classical
  have hbase : RankTurnFamilyHypotheses m n r E Finset.univ lengths cores coreRoots
      (words ∅) (familyOcc ∅) (familyRoots ∅) (familyLeft ∅) (familyRight ∅) := by
    simpa only [Finset.sdiff_empty] using hCert.stage ∅
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hjFace := hCert.face ∅ j hj
  have hnew : RankTurnFamilyHypotheses m n r E (Finset.univ.erase j) lengths cores coreRoots
      (words {j}) (familyOcc {j}) (familyRoots {j}) (familyLeft {j}) (familyRight {j}) := by
    simpa only [Finset.sdiff_singleton_eq_erase] using hCert.stage {j}
  obtain ⟨observer, root, core, coreRoot, P, Q, hO, hinverse, _, hDiagram⟩ :=
    exists_initial_complement_observer m n hm hn hbound r hr hprev hCert.graph hbase
      (fun k => (hCert.original_bounds k).1) j (hCert.original_bounds j).2
      hjFace.2.1 (familyOcc {j}) (familyRoots {j}) (familyLeft {j}) (familyRight {j})
      hnew (by simpa only [Finset.sdiff_empty, Finset.insert_empty] using hjFace.2.2)
  have hactive (T : Finset (Fin N)) :
      (Finset.univ.erase j) \ T = Finset.univ \ insert j T := by
    rw [Finset.erase_sdiff_comm, Finset.sdiff_insert]
  obtain ⟨observerOcc, observerRoots, observerLeft, observerRight,
      hocc₀, hroot₀, _, _, hstage, hface⟩ :=
    exists_coherent_rank_turn_observer m n hm hn hbound r hr hprev hCert.graph
      (fun T => words (insert j T)) (fun T => familyOcc (insert j T))
      (fun T => familyRoots (insert j T)) (fun T => familyLeft (insert j T))
      (fun T => familyRight (insert j T))
      (by
        intro T _
        rw [hactive T]
        exact hCert.stage (insert j T))
      (by
        intro T _ i hi _
        have hi' : i ∉ insert j T := by
          rw [hactive T] at hi
          exact (Finset.mem_sdiff.mp hi).2
        exact family_passive_middle_upper hm hn hbound hr hprev hCert (insert j T) i hi')
      (by
        intro T _ i hi
        have hi' : i ∈ Finset.univ \ insert j T := by rwa [hactive T] at hi
        simpa only [hactive T, Finset.insert_comm] using hCert.face (insert j T) i hi')
      hO
  refine ⟨core, coreRoot, observerOcc, observerRoots, observerLeft, observerRight, ?_, ?_, ?_, ?_⟩
  · simpa only [hocc₀, hroot₀] using hCert.source.symm.trans hinverse
  · intro T hT
    simpa only [hactive T] using hstage T hT
  · intro T hT i hi
    exact hface T hT i hi
  · simpa only [hocc₀, hroot₀, Finset.insert_empty] using hDiagram

end BurnsideX.Proof
