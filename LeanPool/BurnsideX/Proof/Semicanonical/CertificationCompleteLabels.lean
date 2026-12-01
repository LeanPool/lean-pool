/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLabelIndex

/-! # Complete ordered enumerations of the same source agree -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two complete families of the same source have a bijective ordered
identification of all original labels. Literal marked positions determine
the labels; long aligned periods determine their roots and period lengths. -/
theorem exists_complete_certification_label_map
    {m n r N M : ℕ} (hn : 16 ≤ n) {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {left right : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words occ roots left right sideOcc sideRoots)
    {E' : Fin M → Fin M → Prop} [DecidableRel E']
    {lengths' : Fin M → ℕ} {cores' : Fin M → List (Fin m × Bool)}
    {coreRoots' : Fin M → FreeGroup (Fin m)}
    {words' : Finset (Fin M) → FreeGroup (Fin m)}
    {occ' sideOcc' : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots' sideRoots' : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {left' right' : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (h' : RankCertificationFamilyHypotheses m n r M A E' lengths' cores' coreRoots'
      words' occ' roots' left' right' sideOcc' sideRoots') :
    ∃ f : Fin N → Fin M, StrictMono f ∧ Function.Surjective f ∧
      ∀ j, occ' ∅ (f j) = occ ∅ j ∧ roots' ∅ (f j) = roots ∅ j ∧
        lengths' (f j) = lengths j := by
  classical
  have hactive (j : Fin N) : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hactive' (k : Fin M) : k ∈ Finset.univ \ (∅ : Finset (Fin M)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hchoose : ∀ j : Fin N, ∃ k : Fin M,
      occ' ∅ k = occ ∅ j ∧ roots' ∅ k = roots ∅ j := by
    intro j
    obtain ⟨K, hperiod⟩ := (h.stage ∅).fractional j (hactive j)
    obtain ⟨k, hk, _⟩ := exists_unique_rank_certification_label_index hn h' (occ ∅ j)
      (roots ∅ j) K (by simpa only [h.source] using (h.stage ∅).maximal j (hactive j))
      ((h.stage ∅).relator j (hactive j)) hperiod
      (by simpa only [(h.stage ∅).period_length j (hactive j)] using (h.original_bounds j).1)
    exact ⟨k, hk⟩
  choose f hf using hchoose
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    apply h'.ordered.lt_iff_lt.mp
    rw [(hf i).1, (hf j).1]
    exact h.ordered hij
  · intro k
    have hmem : occ' ∅ k ∈ Set.range (occ ∅) := by
      rw [h.complete]
      have hmem' : occ' ∅ k ∈ Set.range (occ' ∅) := ⟨k, rfl⟩
      rw [h'.complete] at hmem'
      exact hmem'
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, h'.ordered.injective ?_⟩
    exact congrArg (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
      t.1.length) ((hf j).1.trans hj)
  · intro j
    refine ⟨(hf j).1, (hf j).2, ?_⟩
    rw [← (h'.stage ∅).period_length (f j) (hactive' (f j)), (hf j).2]
    exact (h.stage ∅).period_length j (hactive j)

end BurnsideX.Proof
