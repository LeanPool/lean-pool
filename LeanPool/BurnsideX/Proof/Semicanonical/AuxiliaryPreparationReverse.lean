/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BandLaws
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationStepInversion
public import LeanPool.BurnsideX.Proof.Turns.ChainInversion

/-! # Reverse the same selected auxiliary preparation history -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: reverse every literal cut and turn of this SAME selected
history. The cancellation word X is unchanged, the outside pieces exchange
and invert, and the prepared endpoint is exactly C inverse. This includes
the actual terminal short-middle and rank-two correction geometry; choosing
an unrelated inverse preparation would not supply endpoint transport. -/
theorem rank_auxiliary_prepared_history_reverse (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B p q X C L Q R U V : FreeGroup (Fin m))
    (h : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A B p q X C L Q R U V) :
    RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      B⁻¹ A⁻¹ q⁻¹ p⁻¹ X C⁻¹ R⁻¹ Q⁻¹ L⁻¹ V⁻¹ U⁻¹ := by
  have hinitial : rankCanonicalForm n (s - 1) (B⁻¹ * A⁻¹) =
      (rankCanonicalForm n (s - 1) (A * B))⁻¹ := by
    rw [← mul_inv_rev, (hprev (s - 1) le_rfl).inv]
  refine {
    old_triangle := ?_
    canonical := canonicalWords_inv (hprev (s - 1) le_rfl) C h.canonical
    bounded := ?_
    coset := ?_
    word := ?_
    left := ?_
    right := ?_
    reduced := ?_
    retained_prefix := ?_
    suffix := ?_
    middle := rank_preparation_middle_inv m n hm hn hbound s (by omega) hprev Q h.middle
    trace := ?_
    aligned := ?_
    selected_run := ?_ }
  · obtain ⟨e₁, e₂, e₃, hreal⟩ := h.old_triangle
    exact ⟨e₂⁻¹, e₁⁻¹, e₃⁻¹, hreal.reverse hprev⟩
  · intro hlarge
    have hback := hlarge.inv_of_core n s (by omega) (by omega) hprev
    exact h.bounded (by simpa only [inv_inv] using hback)
  · simpa only [map_mul, map_inv, mul_inv_rev] using congrArg Inv.inv h.coset
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev h.word
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev h.right
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev h.left
  · have hredinv : FreeGroup.IsReduced
        (FreeGroup.invRev (L.toWord ++ U.toWord ++ V.toWord ++ R.toWord)) := by
      apply FreeGroup.isReduced_iff_reduce_eq.mpr
      rw [FreeGroup.reduce_invRev, h.reduced.reduce_eq]
    simpa only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv, List.append_assoc]
      using hredinv
  · simpa only [FreeGroup.toWord_inv] using invRev_isSuffix h.suffix
  · simpa only [FreeGroup.toWord_inv] using invRev_isPrefix h.retained_prefix
  · rw [hinitial]
    exact rank_measured_turn_chain_inv m n hm hn hbound s (by omega) hprev h.trace
  · intro hRq hLp
    rw [hinitial, ← h.aligned (inv_injective hLp) (inv_injective hRq)]
  · obtain ⟨N, H, P, M, S, hH₀, hP₀, hS₀, hH, hP, hM, hS,
      hstates, hfree, hsteps⟩ := h.selected_run
    refine ⟨N, (fun k => (H k)⁻¹), (fun k => (S k)⁻¹),
      (fun k => (M k)⁻¹), (fun k => (P k)⁻¹), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg Inv.inv hH₀).trans hinitial.symm
    · exact congrArg Inv.inv hS₀
    · exact congrArg Inv.inv hP₀
    · exact congrArg Inv.inv hH
    · exact congrArg Inv.inv hS
    · exact congrArg Inv.inv hM
    · exact congrArg Inv.inv hP
    · intro k hk
      obtain ⟨hcan, hword, hprefix, hsuffix, hmiddle⟩ := hstates k hk
      refine ⟨canonicalWords_inv (hprev (s - 1) le_rfl) (H k) hcan, ?_, ?_, ?_,
        rank_preparation_middle_inv m n hm hn hbound s (by omega) hprev (M k) hmiddle⟩
      · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc] using
          congrArg FreeGroup.invRev hword
      · simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hsuffix
      · simpa only [FreeGroup.toWord_inv] using invRev_isPrefix hprefix
    · intro k hk
      exact rank_marker_free_word_inv (by omega) (by omega) hprev (M k) (hfree k hk)
    · intro k hk
      exact (hsteps k hk).inv m n hm hn hbound s hs hprev

end BurnsideX.Proof
