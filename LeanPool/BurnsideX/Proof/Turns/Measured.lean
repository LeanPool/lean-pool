/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface

/-! # Turns retaining the measure bound of their designated occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- a rank turn with a designated occurrence of
actual measure at least μ. The same occurrence must witness the output. -/
def IsRankTurnAtLeast {m : ℕ} (n r : ℕ) (μ : ℚ)
    (A B : FreeGroup (Fin m)) : Prop :=
    A ∈ canonicalWords n (r - 1) ∧
        ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
          IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
          u <+: (List.replicate K a.toWord).flatten ∧
          μ * (a.toWord.length : ℚ) ≤ (u.length : ℚ) ∧
          B = rankCanonicalForm n (r - 1)
            (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)

/-- the defining measured-turn characterization. A large
occurrence elsewhere in A cannot witness a turn of a different occurrence. -/
theorem isRankTurnAtLeast_iff {m : ℕ} (n r : ℕ) (μ : ℚ) (A B : FreeGroup (Fin m)) :
    IsRankTurnAtLeast n r μ A B ↔ A ∈ canonicalWords n (r - 1) ∧
      ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
        IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
        u <+: (List.replicate K a.toWord).flatten ∧
        μ * (a.toWord.length : ℚ) ≤ (u.length : ℚ) ∧
        B = rankCanonicalForm n (r - 1)
          (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) := by
  rfl

/-- Forgetting the designated measure bound gives the actual rank turn. -/
theorem IsRankTurnAtLeast.isRankTurn {m n r : ℕ} {μ : ℚ} {A B : FreeGroup (Fin m)}
    (h : IsRankTurnAtLeast n r μ A B) : IsRankTurn n r A B := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, _, hB⟩ := (isRankTurnAtLeast_iff n r μ A B).mp h
  exact (isRankTurn_iff n r A B).mpr ⟨hA, L, u, R, a, K, hmax, ha, hu, hB⟩

/-- Lowering the threshold preserves the same designated turn witness. -/
theorem IsRankTurnAtLeast.mono_threshold {m n r : ℕ} {μ ν : ℚ} {A B : FreeGroup (Fin m)}
    (hνμ : ν ≤ μ) (h : IsRankTurnAtLeast n r μ A B) : IsRankTurnAtLeast n r ν A B := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ := (isRankTurnAtLeast_iff n r μ A B).mp h
  exact (isRankTurnAtLeast_iff n r ν A B).mpr ⟨hA, L, u, R, a, K, hmax, ha, hu,
    (mul_le_mul_of_nonneg_right hνμ (Nat.cast_nonneg _)).trans hmeasure, hB⟩

/-- A supplied period-indexed occurrence in a bounded ambient word respects
that bound. No unindexed short-occurrence measure is assumed. -/
theorem IsMaximalRankOccurrence.length_le_of_not_hasLargeRankPower {m : ℕ}
    (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (μ : ℚ) (A : FreeGroup (Fin m))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hsmall : ¬HasLargeRankPower n r μ A) : (u.length : ℚ) ≤ μ * (a.toWord.length : ℚ) := by
  apply le_of_not_gt
  intro hlong
  have haprop := root_properties_of_pow_mem_relators n r hn hr a ha
  have hword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  exact hsmall ((hasLargeRankPower_iff n r μ A).mpr
    ⟨a, haprop.1, haprop.2, ha, K, u, hu.isInfix, ⟨L, R, hword.symm⟩, hlong⟩)

end BurnsideX.Proof
