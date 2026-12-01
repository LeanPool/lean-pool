/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLabelIndex

/-! # Identifying the common eligible labels after a change of source word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The labels of one signed corner which remain eligible have a unique
order-preserving identification in any complete certification enumeration of
that same word. The identification preserves full marks, aligned roots and
period lengths; it does not identify independently chosen protected cores. -/
theorem exists_rank_certification_common_label_map
    {m n r N M : ℕ} (hn : 16 ≤ n)
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (base S : Finset (Fin N))
    (heligible : ∀ j ∈ S,
      78 * (signedRoots base j).toWord.length ≤ (signedOcc base j).2.1.length)
    {otherE : Fin M → Fin M → Prop} [DecidableRel otherE]
    {otherLengths : Fin M → ℕ} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    (hOther : RankCertificationFamilyHypotheses m n r M (words base) otherE otherLengths
      otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
      otherSideOcc otherSideRoots) :
    ∃ f : {j : Fin N // j ∈ S} → Fin M, StrictMono f ∧
      (∀ j, otherOcc ∅ (f j) = signedOcc base j.val ∧
        otherRoots ∅ (f j) = signedRoots base j.val ∧ otherLengths (f j) = lengths j.val) ∧
      ∀ g : {j : Fin N // j ∈ S} → Fin M,
        (∀ j, otherOcc ∅ (g j) = signedOcc base j.val) → g = f := by
  classical
  have hchoose : ∀ j : {j : Fin N // j ∈ S}, ∃ k : Fin M,
      otherOcc ∅ k = signedOcc base j.val ∧ otherRoots ∅ k = signedRoots base j.val := by
    intro j
    have hside := hSigned.side base j.val
    obtain ⟨K, hperiod⟩ := hside.fractional
    obtain ⟨k, hk, _⟩ := exists_unique_rank_certification_label_index hn hOther
      (signedOcc base j.val) (signedRoots base j.val) K hside.maximal hside.relator hperiod
      (heligible j.val j.property)
    exact ⟨k, hk⟩
  choose f hf using hchoose
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    apply hOther.ordered.lt_iff_lt.mp
    rw [(hf i).1, (hf j).1]
    exact hSigned.ordered base (show i.val < j.val from hij)
  · intro j
    refine ⟨(hf j).1, (hf j).2, ?_⟩
    have hactive : f j ∈ Finset.univ \ (∅ : Finset (Fin M)) := by
      simp only [Finset.sdiff_empty, Finset.mem_univ]
    rw [← (hOther.stage ∅).period_length (f j) hactive, (hf j).2]
    exact (hSigned.side base j.val).period_length
  · intro g hg
    funext j
    apply hOther.ordered.injective
    exact congrArg (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
      t.1.length) ((hg j).trans (hf j).1.symm)

end BurnsideX.Proof
