/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OrderedSplit
public import LeanPool.BurnsideX.Proof.Turns.CanonicalSuffixTurn
public import LeanPool.BurnsideX.Proof.Turns.ProductCancelledTurn

/-! # Canonical factors and the cancelled face of the second merging diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Construct the two factor turns at the literal cut before the right
occurrence. In particular the right turn keeps Z₁ as its left factor.
The construction assumes neither solidarity nor a fourth-corner identity. -/
theorem exists_canonical_merging_factor_turns (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B₁ B₂ a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R M z T : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten) (horder : L.length < M.length)
    (hulong : 47 * a.toWord.length ≤ u.length) (hzlong : 31 * b.toWord.length ≤ z.length)
    (hB₁ : B₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hB₂ : B₂ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk z * FreeGroup.mk T)) :
    ∃ W₁ W₂ : FreeGroup (Fin m), ∃ v S : List (Fin m × Bool), ∃ N : ℕ,
      IsMaximalRankOccurrence n r (rankCanonicalForm n (r - 1) (FreeGroup.mk M)) L v S ∧
      v <+: (List.replicate N a.toWord).flatten ∧
      u.length < v.length + 31 * a.toWord.length ∧
      W₁ = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk S) ∧
      IsRankTurn n r (rankCanonicalForm n (r - 1) (FreeGroup.mk M)) W₁ ∧
      IsRankTurn n r (rankCanonicalForm n (r - 1) (FreeGroup.mk (z ++ T))) W₂ ∧
      A = rankCanonicalForm n (r - 1)
        (rankCanonicalForm n (r - 1) (FreeGroup.mk M) *
          rankCanonicalForm n (r - 1) (FreeGroup.mk (z ++ T))) ∧
      B₁ = rankCanonicalForm n (r - 1)
        (W₁ * rankCanonicalForm n (r - 1) (FreeGroup.mk (z ++ T))) ∧
      B₂ = rankCanonicalForm n (r - 1)
        (rankCanonicalForm n (r - 1) (FreeGroup.mk M) * W₂) := by
  obtain ⟨W₁, v, S, N, hmaxV, hv, hloss, hW₁, ht₁, hproduct, hd₁⟩ :=
    exists_left_factor_turn_of_ordered_occurrences m n hm hn hbound r hr hprev A B₁ a b
      hA L u R M z T K J hmaxU hmaxZ ha hb hu hz horder hulong hB₁
  have hwordA := ((isMaximalRankOccurrence_iff n r A M z T).mp hmaxZ).2.1
  have hrawRed : FreeGroup.IsReduced (z ++ T) := by
    have hfull := FreeGroup.isReduced_toWord (x := A)
    rw [hwordA, List.append_assoc] at hfull
    exact hfull.right_of_append
  have hrawWord : (FreeGroup.mk (z ++ T)).toWord = z ++ T := by
    rw [FreeGroup.toWord_mk, hrawRed.reduce_eq]
  have hsuffix : (FreeGroup.mk (z ++ T)).toWord <:+ A.toWord := by
    rw [hrawWord, hwordA, List.append_assoc]
    exact ⟨M, rfl⟩
  have hsplit : A = FreeGroup.mk M * FreeGroup.mk (z ++ T) := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, List.append_assoc] using
      congrArg FreeGroup.mk hwordA
  obtain ⟨W₂, _, _, _, _, _, _, _, _, _, _, ht₂, _, hd₂⟩ :=
    exists_turn_in_canonical_suffix m n hm hn hbound r hr hprev A B₂
      (FreeGroup.mk (z ++ T)) (FreeGroup.mk M) b hA hsuffix hsplit hb M [] z T [] J
      (by simpa only [List.nil_append] using hmaxZ)
      (by simpa only [List.nil_append] using hz)
      (by simpa only [List.nil_append] using hrawWord) hzlong
      (by simpa only [List.nil_append] using hB₂)
  exact ⟨W₁, W₂, v, S, N, hmaxV, hv, hloss, hW₁, ht₁, ht₂, hproduct, hd₁, hd₂⟩

end BurnsideX.Proof
