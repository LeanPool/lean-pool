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
public import LeanPool.BurnsideX.Proof.Turns.MarkedCubeComparison
public import Mathlib.Data.Finset.Image

/-! # A common ordered subfamily inside a rebased certification cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Any ordered subfamily, disjoint from a fixed processed base, retains
the marked-cube laws. Its words are the actual original corner words, rather
than a second choice of a coherent family. This permits comparing separately
constructed certification enumerations on their common eligible labels. -/
theorem rank_certification_marked_cube_restrict {ι : Type*} [LinearOrder ι]
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (f : ι → Fin N) (hf : StrictMono f) (base : Finset (Fin N))
    (hbase : ∀ i, f i ∉ base) :
    RankMarkedTurnCubeHypotheses m n r
      (fun T : Finset ι => words (T.image f ∪ base))
      (fun T i => signedOcc (T.image f ∪ base) (f i))
      (fun T i => signedRoots (T.image f ∪ base) (f i)) := by
  classical
  have hnot (T : Finset ι) (i : ι) (hi : i ∉ T) : f i ∉ T.image f ∪ base := by
    intro hmem
    rcases Finset.mem_union.mp hmem with himage | hbaseMem
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp himage
      exact hi (hf.injective heq ▸ hj)
    · exact hbase i hbaseMem
  have hinsert (T : Finset ι) (i : ι) :
      (insert i T).image f ∪ base = insert (f i) (T.image f ∪ base) := by
    rw [Finset.image_insert, Finset.insert_union]
  refine {
    maximal := fun T j _ => (hSigned.side (T.image f ∪ base) (f j)).maximal
    relator := fun T j _ => (hSigned.side (T.image f ∪ base) (f j)).relator
    fractional := fun T j _ => (hSigned.side (T.image f ∪ base) (f j)).fractional
    long := ?_
    output := ?_
    before := ?_
    after := ?_ }
  · intro T j _
    have hside := hSigned.side (T.image f ∪ base) (f j)
    simpa only [hside.period_length] using hside.lower
  · intro T i hi
    have hside := hSigned.side (T.image f ∪ base) (f i)
    simpa only [hinsert, ite_eq_right (hnot T i hi)] using hside.output
  · intro T i j hi _hj hji
    have hne : f j ≠ f i := ne_of_lt (hf hji)
    have hface := hSigned.face (T.image f ∪ base) (f i) (hnot T i hi) (f j) hne
    simpa only [hinsert] using (hface.before_context (hf hji)).1
  · intro T i j hi _hj hij
    have hne : f j ≠ f i := (ne_of_lt (hf hij)).symm
    have hface := hSigned.face (T.image f ∪ base) (f i) (hnot T i hi) (f j) hne
    simpa only [hinsert] using (hface.after_context (hf hij)).1

end BurnsideX.Proof
