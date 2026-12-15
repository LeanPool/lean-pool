/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedComplementPair
public import LeanPool.BurnsideX.Proof.Turns.BoundedComplementPair

/-! # Actual diagrams in either direction of a bounded signed face -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A bounded actual signed side has its actual diagram in either toggle
direction. When it was already processed, the reverse-pair construction
recovers the prescribed original occurrence and its marked cut. -/
theorem RankCertificationSignedFamilyHypotheses.exists_diagram_of_bounded_side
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
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (j : Fin N)
    (hsideUpper : (signedOcc T j).2.1.length ≤ (n - 46) * (signedRoots T j).toWord.length) :
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (signedOcc T j).1
        ((signedRoots T j ^ n)⁻¹ * FreeGroup.mk (signedOcc T j).2.1).toWord
        (words (if j ∈ T then T.erase j else insert j T)) p d₁ d₂ d₃ e
        (signedRoots (if j ∈ T then T.erase j else insert j T) j) middle tail
        (signedOcc (if j ∈ T then T.erase j else insert j T) j) (lengths j) := by
  by_cases hj : j ∈ T
  · have hpair := h.marked_complement_pair hupper T j hj
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hdiagram⟩ :=
      hpair.exists_reverse_diagram hm hn hbound hr hprev hsideUpper
    have horiginal := (h.side (T.erase j) j).unprocessed (Finset.notMem_erase j T)
    have hperiod := (h.side T j).period_length
    exact ⟨p, d₁, d₂, d₃, e, middle, tail, by
      simpa only [ite_eq_left hj, horiginal.1, horiginal.2, hperiod] using hdiagram⟩
  · obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hdiagram⟩ :=
      h.processed_diagram (insert j T) j (Finset.mem_insert_self j T)
    have horiginal := (h.side T j).unprocessed hj
    exact ⟨p, d₁, d₂, d₃, e, middle, tail, by
      simpa only [Finset.erase_insert hj, horiginal.1, horiginal.2,
        ite_eq_right hj] using hdiagram⟩

end BurnsideX.Proof
