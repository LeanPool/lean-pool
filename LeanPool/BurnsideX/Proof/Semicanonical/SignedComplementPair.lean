/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementPairInterface

/-! # The actual two sides of one processed certification label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Extract the two actual opposite sides and the stored forward diagram.
The original occurs at the erased corner, where its upper bound applies.
No upper bound is inferred for the processed observer. -/
theorem RankCertificationSignedFamilyHypotheses.marked_complement_pair
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (T : Finset (Fin N)) (i : Fin N) (hi : i ∈ T) :
    RankMarkedComplementPairHypotheses m n r (words (T.erase i)) (words T)
      (familyOcc (T.erase i) i) (signedOcc T i)
      (familyRoots (T.erase i) i) (signedRoots T i) := by
  have hnot := Finset.notMem_erase i T
  have hsource := h.side (T.erase i) i
  have htarget := h.side T i
  have horig := hsource.unprocessed hnot
  have hlen : (familyRoots (T.erase i) i).toWord.length = lengths i := by
    simpa only [horig.2] using hsource.period_length
  exact {
    source_canonical := hsource.canonical
    target_canonical := htarget.canonical
    original_maximal := by simpa only [horig.1] using hsource.maximal
    original_relator := by simpa only [horig.2] using hsource.relator
    original_fractional := by simpa only [horig.1, horig.2] using hsource.fractional
    original_lower := by simpa only [horig.1, hlen] using hsource.lower
    original_upper := hupper (T.erase i) i hnot
    observer_maximal := htarget.maximal
    observer_relator := htarget.relator
    observer_fractional := htarget.fractional
    period_length := htarget.period_length.trans hlen.symm
    observer_lower := by simpa only [hlen] using htarget.lower
    forward := by
      simpa only [ite_eq_right hnot, Finset.insert_erase hi, horig.1, horig.2] using hsource.output
    backward := by simpa only [ite_eq_left hi] using htarget.output
    diagram := by simpa only [hlen] using h.processed_diagram T i hi }

end BurnsideX.Proof
