/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # Reflect the actual separate caps and fractional middle of a preparation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Literal current-rank freeness is stable under inversion, using only the
earlier core interface for inverse stability of current relators. -/
theorem rank_marker_free_word_inv {m n s exponent : ℕ} (hn : 0 < n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (D : FreeGroup (Fin m))
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate exponent b.toWord).flatten <:+: D.toWord) :
    ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate exponent b.toWord).flatten <:+: D⁻¹.toWord := by
  intro b hb hsub
  have hbinv : b⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s hn hs hprev (b ^ n) hb
  apply hfree b⁻¹ hbinv
  simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate,
    FreeGroup.invRev_invRev] using invRev_isInfix hsub

/-- Reflect both supplied caps separately and align the inverse fractional
part at its own endpoint. No freeness of their concatenation is asserted. -/
theorem rank_preparation_middle_inv (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (Q : FreeGroup (Fin m))
    (hmiddle : ∃ D E : FreeGroup (Fin m), ∃ z : List (Fin m × Bool),
      Q.toWord = D.toWord ++ z ++ E.toWord ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
      (z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
        b ^ n ∈ relators n s ∧ z <+: (List.replicate K b.toWord).flatten)) :
    ∃ D E : FreeGroup (Fin m), ∃ z : List (Fin m × Bool),
      Q⁻¹.toWord = D.toWord ++ z ++ E.toWord ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
      (z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
        b ^ n ∈ relators n s ∧ z <+: (List.replicate K b.toWord).flatten) := by
  obtain ⟨D, E, z, hword, hD, hE, hz⟩ := hmiddle
  refine ⟨E⁻¹, D⁻¹, FreeGroup.invRev z, ?_,
    rank_marker_free_word_inv (by omega) hs hprev E hE,
    rank_marker_free_word_inv (by omega) hs hprev D hD, ?_⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc]
      using congrArg FreeGroup.invRev hword
  · rcases hz with hz | ⟨b, K, hb, hz⟩
    · exact Or.inl (by rw [hz]; rfl)
    · obtain ⟨c, J, hc, _hlen, hperiod⟩ := exists_inverse_rank_fractional_prefix
        m n hm hn hbound s hs hprev b hb z K hz
      exact Or.inr ⟨c, J, hc, hperiod⟩

/-- The same rank-two middle keeps its two-run caps under reflection. -/
theorem RankTwoMiddleShapeHypotheses.inv (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    {Q : FreeGroup (Fin m)} {D z E : List (Fin m × Bool)}
    (h : RankTwoMiddleShapeHypotheses m n Q D z E) :
    RankTwoMiddleShapeHypotheses m n Q⁻¹
      (FreeGroup.invRev E) (FreeGroup.invRev z) (FreeGroup.invRev D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, List.append_assoc]
      using congrArg FreeGroup.invRev h.word
  · obtain ⟨c, d, K, L, hE⟩ := h.right
    refine ⟨(d.1, !d.2), (c.1, !c.2), L, K, ?_⟩
    rw [hE, FreeGroup.invRev_append]
    simp only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
  · obtain ⟨c, d, K, L, hD⟩ := h.left
    refine ⟨(d.1, !d.2), (c.1, !c.2), L, K, ?_⟩
    rw [hD, FreeGroup.invRev_append]
    simp only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
  · rcases h.periodic with hz | ⟨b, K, hb, hz⟩
    · exact Or.inl (by rw [hz]; rfl)
    · obtain ⟨c, J, hc, _hlen, hperiod⟩ := exists_inverse_rank_fractional_prefix
        m n hm hn hbound 2 (by omega) hprev b hb z K hz
      exact Or.inr ⟨c, J, hc, hperiod⟩

end BurnsideX.Proof
