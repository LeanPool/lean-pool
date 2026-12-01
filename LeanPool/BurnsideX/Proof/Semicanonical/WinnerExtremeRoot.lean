/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerExtremePersistence

/-! # The aligned root retained by the first processed occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Preserving the actual left context and the fixed-core prefix preserves
the ALIGNED root of the first processed label. Length equality alone is not
used to identify its phase. -/
theorem RankCertificationSignedFamilyHypotheses.root_eq_singleton_of_first_processed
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
    (hn : 16 ≤ n) (hr : 0 < r) (i : Fin N) (T : Finset (Fin N))
    (hi : i ∈ T) (hmin : ∀ k ∈ T, i ≤ k) :
    signedRoots T i = signedRoots {i} i := by
  have hprefix := h.prefix_through_processed_core_eq_singleton i T hi hmin
  have hleft := h.left_context_eq_singleton_of_first_processed i T hi hmin
  have hreserve : signedLeft T i = signedLeft {i} i := by
    apply List.append_cancel_right (bs := sideCores i true)
    apply List.append_cancel_left (as := (signedOcc {i} i).1)
    simpa only [List.append_assoc, hleft] using hprefix
  have hbodyT := h.core_decomposition T i
  rw [ite_eq_left hi] at hbodyT
  have hbodyS := h.core_decomposition {i} i
  simp only [Finset.mem_singleton_self, ↓reduceIte] at hbodyS
  have hpreT : signedLeft {i} i ++ sideCores i true <+: (signedOcc T i).2.1 :=
    ⟨signedRight T i, by simpa only [hreserve] using hbodyT.symm⟩
  have hpreS : signedLeft {i} i ++ sideCores i true <+: (signedOcc {i} i).2.1 :=
    ⟨signedRight {i} i, hbodyS.symm⟩
  obtain ⟨K, hperiodT⟩ := (h.side T i).fractional
  obtain ⟨J, hperiodS⟩ := (h.side {i} i).fractional
  exact eq_of_aligned_rank_periods_long n r hn hr (signedRoots T i) (signedRoots {i} i)
    (h.side T i).relator (h.side {i} i).relator
    (signedLeft {i} i ++ sideCores i true) K J (hpreT.trans hperiodT) (hpreS.trans hperiodS)
    (by rw [(h.side T i).period_length, List.length_append];
        exact (h.core_long i true).trans (Nat.le_add_left _ _))

end BurnsideX.Proof
